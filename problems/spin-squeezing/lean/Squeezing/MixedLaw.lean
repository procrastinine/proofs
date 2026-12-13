module

public import Squeezing.SignedReadout
public import Squeezing.ThermalTail

@[expose] public section

/-!
# Independent signs in the polarization basis

A spin with polarization $p$ along the first axis is the mixture of
the two eigenvectors of $\sigma_x$ with probabilities $(1\pm p)/2$.
The collective readout will need only the first two sign moments.
-/

noncomputable section
namespace Squeezing.Mixed

open Exchange ThermalQuench

variable {N : ℕ}

def bias (p : ℝ) (s : Bool) : ℝ := (1+p*sgn s)/2

def law (p : ℝ) (b : Config N) : ℝ := ∏ i, bias p (b i)

def average (w f : Config N → ℝ) := ∑ b, w b * f b

theorem independent (p : ℝ) (f : Fin N → Bool → ℝ) :
    average (law p) (fun b => ∏ i, f i (b i)) =
      ∏ i, ∑ s, bias p s * f i s := by
  simp only [average,law,←Finset.prod_mul_distrib,Fintype.prod_sum]

theorem bias_total (p : ℝ) : ∑ s, bias p s = 1 := by
  simp [bias,sgn]
  ring

theorem bias_sign (p : ℝ) : ∑ s, bias p s * sgn s = p := by
  simp [bias,sgn]
  ring

theorem law_nonnegative {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (b : Config N) :
    0 ≤ law p b := by
  apply Finset.prod_nonneg
  intro i _
  cases h : b i <;> simp [bias,sgn] <;> linarith

theorem law_total (N : ℕ) (p : ℝ) : ∑ b : Config N, law p b = 1 := by
  simpa only [average,mul_one,Finset.prod_const_one,bias_total] using
      independent p (fun (_ : Fin N) _ => 1)

theorem law_sign (p : ℝ) (i : Fin N) :
    average (law p) (fun b => sgn (b i)) = p := by
  let f (k : Fin N) (s : Bool) : ℝ := if k=i then sgn s else 1
  have hf (b : Config N) : (∏ k, f k (b k)) = sgn (b i) := by simp [f]
  have hg (k : Fin N) : (∑ s, bias p s * f k s) = if k=i then p else 1 := by
    by_cases h : k=i
    · simp only [f,ite_eq_left h,bias_sign]
    · simp only [f,ite_eq_right h,mul_one,bias_total]
  simpa only [hf,hg,Finset.prod_ite_eq',Finset.mem_univ,ite_true] using independent p f

theorem law_pair (p : ℝ) (i j : Fin N) (hij : i ≠ j) :
    average (law p) (fun b => sgn (b i)*sgn (b j)) = p^2 := by
  let f (k : Fin N) (s : Bool) : ℝ :=
    (if k=i then sgn s else 1) * (if k=j then sgn s else 1)
  have hf (b : Config N) : (∏ k, f k (b k)) = sgn (b i)*sgn (b j) := by
    simp only [f,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true]
  have hg (k : Fin N) : (∑ s, bias p s * f k s) =
      (if k=i then p else 1) * (if k=j then p else 1) := by
    by_cases hi : k=i
    · subst k
      simp only [f,ite_true,ite_eq_right hij,mul_one,bias_sign]
    by_cases hj : k=j
    · simp only [f,ite_eq_right hi,ite_eq_left hj,one_mul,bias_sign]
    · simp only [f,ite_eq_right hi,ite_eq_right hj,mul_one,bias_total]
  simpa only [hf,hg,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,
    ite_true,pow_two] using independent p f

/-- Pairwise independence is enough for first and second spin moments. -/
structure Signs (w : Config N → ℝ) (p : ℝ) : Prop where
  nonneg : ∀ b, 0 ≤ w b
  total : ∑ b, w b = 1
  first : ∀ i, average w (fun b => sgn (b i)) = p
  second : ∀ i j, i ≠ j → average w (fun b => sgn (b i)*sgn (b j)) = p^2

theorem signs (N : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) : Signs (N:=N) (law p) p :=
  ⟨law_nonnegative hp hp',law_total N p,law_sign p,law_pair p⟩

theorem average_sum {ι : Type*} [Fintype ι] (w : Config N → ℝ)
    (f : Config N → ι → ℝ) :
    average w (fun b => ∑ i, f b i) = ∑ i, average w (fun b => f b i) := by
  simp only [average,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem average_scale (w f : Config N → ℝ) (c : ℝ) :
    average w (fun b => c*f b) = c*average w f := by
  simp only [average,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  ring

theorem average_scale' (w f : Config N → ℝ) (c : ℝ) :
    average w (fun b => f b*c) = average w f*c := by
  simp only [average,Finset.sum_mul, mul_assoc]

theorem average_div (w f : Config N → ℝ) (c : ℝ) :
    average w (fun b => f b/c) = average w f/c := by
  simp only [div_eq_mul_inv,average_scale']

theorem average_add (w f g : Config N → ℝ) :
    average w (fun b => f b+g b) = average w f+average w g := by
  simp only [average,mul_add,Finset.sum_add_distrib]

theorem average_sub (w f g : Config N → ℝ) :
    average w (fun b => f b-g b) = average w f-average w g := by
  simp only [average,mul_sub,Finset.sum_sub_distrib]

theorem average_const {w : Config N → ℝ} (h : ∑ b, w b = 1) (c : ℝ) :
    average w (fun _ => c) = c := by
  rw [average,←Finset.sum_mul,h,one_mul]

end Squeezing.Mixed
