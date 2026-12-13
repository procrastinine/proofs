module

public import Squeezing.ProductEnergyBilinear

@[expose] public section

/-!
# Random directed cuts of a coefficient matrix

Off-diagonal entries are recovered by averaging the edges from the
first class of a fair binary assignment to the second. For each fixed
cut one can replace the two spin arrays by independent copies. Swapping
coordinates outside one class gives a weight-preserving bijection.
-/

noncomputable section
namespace Squeezing.ProductEnergy.TwoPoint

open Exchange Finset

variable {N : ℕ}

def mix (b x y : Config N) : Config N := fun i => if b i then x i else y i

def shuffle (b : Config N) : Config N × Config N ≃ Config N × Config N :=
  let f : Config N × Config N → Config N × Config N :=
    fun z => (mix b z.1 z.2,mix b z.2 z.1)
  have hf : Function.Involutive f := by
    intro z
    refine Prod.ext ?_ ?_ <;> funext i <;> cases h : b i <;> simp [f,mix,h]
  ⟨f,f,hf,hf⟩

theorem mix_weight (b x y : Config N) :
    weight (mix b x y) * weight (mix b y x) = weight x * weight y := by
  unfold weight
  rw [←prod_mul_distrib,←prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases h : b i <;> simp [mix,h,mul_comm]

def cut (W : Fin N → Fin N → ℝ) (b : Config N) (i j : Fin N) :=
  if b i = true ∧ b j = false then W i j else 0

theorem mix_cut (W : Fin N → Fin N → ℝ) (b x y : Config N) :
    bilinear (cut W b) (mix b x y) (mix b y x) = bilinear (cut W b) x x := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  cases h : b i <;> cases g : b j <;> simp [cut,h,g,value,mix]

theorem decouple (W : Fin N → Fin N → ℝ) (b : Config N) (k : ℕ) :
    (∑ x, weight x * (bilinear (cut W b) x x)^(2*k)) =
      ∑ x, ∑ y, weight x * weight y * (bilinear (cut W b) x y)^(2*k) := by
  let F := fun z : Config N × Config N =>
    weight z.1 * weight z.2 * (bilinear (cut W b) z.1 z.2)^(2*k)
  have he (x y : Config N) : F (shuffle b (x,y)) =
      weight x * weight y * (bilinear (cut W b) x x)^(2*k) := by
    change weight (mix b x y) * weight (mix b y x) *
      (bilinear (cut W b) (mix b x y) (mix b y x))^(2*k) = _
    rw [mix_weight,mix_cut]
  change _ = ∑ x, ∑ y, F (x,y)
  rw [←Fintype.sum_prod_type F,←(shuffle b).sum_comp F,Fintype.sum_prod_type]
  simp_rw [he,mul_right_comm (weight _) (weight _),←Finset.mul_sum,weight_total,mul_one]

theorem cut_even (W : Fin N → Fin N → ℝ) (b : Config N) (k : ℕ) :
    ∑ x, weight x * (bilinear (cut W b) x x)^(2*k) ≤
      (9*(k:ℝ)*Real.sqrt (∑ i, ∑ j, (W i j)^2))^(2*k) := by
  rw [decouple]
  apply (bilinear_even _ _).trans
  apply pow_le_pow_left₀ (by positivity)
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  unfold cut
  split
  · exact le_rfl
  simp [sq_nonneg]

def fair (b : Config N) := ∏ i, coin (1/2) (b i)

theorem fair_nonneg (b : Config N) : 0 ≤ fair b :=
  prod_nonneg fun _ _ => coin_nonneg (by constructor <;> norm_num) _

theorem fair_total (N : ℕ) : ∑ b : Config N, fair b = 1 :=
  coin_total (fun _ => 1/2)

theorem cut_mass (i j : Fin N) (h : i ≠ j) :
    ∑ b : Config N, fair b * (if b i = true ∧ b j = false then (1:ℝ) else 0) = 1/4 := by
  let f := fun k : Fin N => fun s : Bool =>
    coin (1/2) s * (if k=i then (if s then (1:ℝ) else 0) else 1) *
      (if k=j then (if s then (0:ℝ) else 1) else 1)
  have he (b : Config N) : ∏ k, f k (b k) =
      fair b * (if b i = true ∧ b j = false then (1:ℝ) else 0) := by
    simp only [f,prod_mul_distrib,prod_ite_eq',mem_univ,↓reduceIte]
    cases b i <;> cases b j <;> simp [fair]
  have ht (k : Fin N) : (∑ s, f k s) =
      (if k=i then (1:ℝ)/2 else 1) * (if k=j then (1:ℝ)/2 else 1) := by
    by_cases hi : k = i
    · subst k
      norm_num [f,coin,h]
    by_cases hj : k = j
    · subst k
      norm_num [f,coin,h.symm]
    norm_num [f,coin,hi,hj]
  simp_rw [←he]
  rw [←Fintype.prod_sum f]
  simp_rw [ht]
  rw [prod_mul_distrib]
  norm_num

def off (W : Fin N → Fin N → ℝ) (i j : Fin N) := if i=j then 0 else W i j

theorem cut_entry (W : Fin N → Fin N → ℝ) (i j : Fin N) :
    ∑ b : Config N, fair b * (4*cut W b i j) = off W i j := by
  by_cases h : i=j
  · subst j
    simp [cut,off]
  have hh (b : Config N) : fair b * (4*cut W b i j) =
      fair b * (if b i = true ∧ b j = false then (1:ℝ) else 0) * (4*W i j) := by
    unfold cut
    split <;> ring
  simp_rw [hh]
  rw [←sum_mul,cut_mass i j h,off,ite_eq_right h]
  ring

theorem recover (W : Fin N → Fin N → ℝ) (x : Config N) :
    bilinear (off W) x x = ∑ b, fair b * (4*bilinear (cut W b) x x) := by
  unfold bilinear
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [←cut_entry,Finset.sum_mul,Finset.sum_mul]
  refine sum_congr rfl fun b _ => ?_
  ring

end Squeezing.ProductEnergy.TwoPoint
