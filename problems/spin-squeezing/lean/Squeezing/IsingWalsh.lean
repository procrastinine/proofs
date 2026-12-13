module

public import Squeezing.MixedLaw

@[expose] public section

/-!
# Orthogonal sign measurements on a polarized spin

The amplitudes of a diagonal phase applied to the initial state
have equal modulus. After dividing a measured ket by those amplitudes,
projections onto products of independent signs compute its noise.
-/

noncomputable section
namespace Squeezing.Ising
open ChainOperators Exchange Mixed ThermalQuench
open scoped InnerProductSpace
variable {N : ℕ} {S T : Finset (Fin N)} {i j k : Fin N}
  {p r q s t m u v w a b x y z : ℝ}


def sign (i : Fin N) (b : Config N) := sgn (b i)

def char (S : Finset (Fin N)) (b : Config N) := ∏ i ∈ S, sign i b

def coeff (S : Finset (Fin N)) (f : Config N → ℝ) :=
  average (law 0) (fun b => char S b * f b)

theorem coeff_empty (f : Config N → ℝ) : coeff ∅ f = average (law 0) f := by
  simp [coeff,char]

theorem char_prod (S : Finset (Fin N)) (b : Config N) :
    char S b = ∏ i, if i ∈ S then sgn (b i) else 1 := by
  rw [←Finset.prod_filter,show Finset.univ.filter (· ∈ S) = S by ext; simp]
  rfl

theorem orthogonal (S T : Finset (Fin N)) :
    coeff S (char T) = if S=T then 1 else 0 := by
  let f (i : Fin N) (x : Bool) :=
    (if i ∈ S then sgn x else 1) * (if i ∈ T then sgn x else 1)
  have h (c : Config N) : char S c * char T c = ∏ i, f i (c i) := by
    rw [char_prod,char_prod,←Finset.prod_mul_distrib]
  have he (i) : (∑ x, bias 0 x * f i x) = if (i ∈ S ↔ i ∈ T) then 1 else 0 := by
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> norm_num [f,hs,ht,bias,sgn]
  simp only [coeff,h,independent,he]
  by_cases hst : S = T
  · simp [hst]
  rw [ite_eq_right hst]
  obtain ⟨i,hi⟩ : ∃ i, ¬(i ∈ S ↔ i ∈ T) := by
    by_contra! heq
    exact hst (Finset.ext heq)
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem coeff_const (h : S.Nonempty) (a : ℝ) : coeff S (fun _ => a) = 0 := by
  have he := orthogonal S ∅
  rw [ite_eq_right h.ne_empty] at he
  simp only [coeff,char,Finset.prod_empty,mul_one] at he
  rw [coeff,average_scale']
  exact mul_eq_zero_of_left he _

theorem coeff_sign (S : Finset (Fin N)) (i : Fin N) :
    coeff S (sign i) = if S={i} then 1 else 0 := by
  simpa only [show char {i} = sign i by ext; simp [char]] using orthogonal S {i}

theorem coeff_sum {ι : Type*} [Fintype ι] (S : Finset (Fin N)) (f : ι → Config N → ℝ) :
    coeff S (fun b => ∑ i, f i b) = ∑ i, coeff S (f i) := by
  simp only [coeff,Finset.mul_sum,average_sum]

theorem coeff_scale (S : Finset (Fin N)) (f : Config N → ℝ) (c : ℝ) :
    coeff S (fun b => c*f b) = c*coeff S f := by
  simp only [coeff,mul_left_comm (char S _) c,average_scale]

theorem coeff_add (S : Finset (Fin N)) (f g : Config N → ℝ) :
    coeff S (fun b => f b+g b) = coeff S f + coeff S g := by
  simp only [coeff,mul_add,average_add]

theorem coeff_sub (S : Finset (Fin N)) (f g : Config N → ℝ) :
    coeff S (fun b => f b-g b) = coeff S f - coeff S g := by
  simp only [coeff,mul_sub,average_sub]

def normSq (f : Config N → ℝ) := average (law 0) (fun b => f b^2)

theorem normSq_nonneg (f : Config N → ℝ) : 0 ≤ normSq f :=
  Finset.sum_nonneg fun b _ =>
    mul_nonneg (law_nonnegative le_rfl zero_le_one b) (sq_nonneg _)

theorem bessel {ι : Type*} [Fintype ι] {g : ι → Finset (Fin N)}
    (hg : Function.Injective g) (f : Config N → ℝ) :
    ∑ i, coeff (g i) f ^ 2 ≤ normSq f := by
  classical
  let y (b : Config N) := ∑ i, coeff (g i) f * char (g i) b
  have he (i) : coeff (g i) y = coeff (g i) f := by
    simp only [y,coeff_sum,coeff_scale,orthogonal,hg.eq_iff]
    simp
  have hi (w : Config N → ℝ) : average (law 0) (fun b => y b * w b) =
      ∑ i, coeff (g i) f * coeff (g i) w := by
    simp only [y,Finset.sum_mul,mul_assoc,average_sum,average_scale,coeff]
  have ht := normSq_nonneg (fun b => y b - f b)
  simp only [normSq,sub_sq,mul_assoc,
    average_add,average_sub,average_scale] at ht
  have h₁ := hi y
  simp only [he,←sq] at h₁
  have h₂ := hi f
  simp only [←sq] at h₂
  unfold normSq
  linarith only [ht,h₁,h₂]

theorem first_bound (f : Config N → ℝ) :
    ∑ i : Fin N, coeff {i} f ^ 2 ≤ normSq f :=
  bessel (g:=fun i => {i}) (by intro i j h; simpa using h) f

theorem full_bound (f : Config N → ℝ) :
    ∑ S : Finset (Fin N), coeff S f ^ 2 ≤ normSq f :=
  bessel (g:=id) Function.injective_id f

end Squeezing.Ising
