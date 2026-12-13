import Kpz.Profile.WaveExchangeFactors
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# A width-independent sum over rectangular cells
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Filter Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator Topology Kronecker ComplexConjugate

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {d a s t : ℕ}


namespace Cells

def weight (s a : ℕ) := ∑ r ∈ range s, ∑ i ∈ range a,
  (1:ℝ) / (((r+1+i:ℕ):ℝ)^2)

lemma weight_pos (s a : ℕ) : 0 ≤ weight s a := by
  unfold weight
  positivity

lemma column_sum (s i : ℕ) :
    ∑ r ∈ range s, (1:ℝ)/(((r+1+i:ℕ):ℝ)^2) ≤ 2/((i:ℝ)+1) := by
  calc
    _ ≤ ∑ r ∈ range s, (2/((r:ℝ)+1+i) - 2/((r+1:ℕ)+1+(i:ℝ))) := by
      apply Finset.sum_le_sum
      intro r _
      push_cast
      have h : 1 ≤ (r:ℝ)+1+i := by linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) i]
      rw [show (r:ℝ)+1+1+i = (r:ℝ)+1+i+1 by ring]
      generalize (r:ℝ)+1+i = z at *
      field_simp
      linarith
    _ ≤ _ := by
      rw [sum_range_sub' (fun r => 2/((r:ℝ)+1+i)),Nat.cast_zero,zero_add,add_comm (1:ℝ)]
      exact sub_le_self _ (by positivity)

lemma weight_bound (ha : a ≤ d) (hd : 2 ≤ d) (s : ℕ) :
    weight s a ≤ 4*Real.log (2*(d:ℝ)) := by
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  rw [weight,Finset.sum_comm]
  calc
    _ ≤ ∑ i ∈ range a, 2/((i:ℝ)+1) := Finset.sum_le_sum fun i _ => column_sum s i
    _ ≤ ∑ i ∈ range d, 2/((i:ℝ)+1) :=
      sum_le_sum_of_subset_of_nonneg (range_mono ha) (fun _ _ _ => by positivity)
    _ = 2*(harmonic d : ℝ) := by
      simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
      simp only [Nat.cast_add,Nat.cast_one,
        Finset.mul_sum,div_eq_mul_inv]
    _ ≤ _ := by
      have hl := Real.log_le_log (by norm_num : (0:ℝ)<2) hd'
      rw [Real.log_mul (by norm_num) (by positivity)]
      linarith only [Real.log_two_gt_d9,hl,harmonic_le_one_add_log d]

/-- A product estimate with a quadratic error and no exponential remainder. -/
lemma prod_lower {α : Type} (S : Finset α) (f : α → ℝ)
    (h : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) :
    1 - ∑ i ∈ S, f i ≤ ∏ i ∈ S, (1-f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [prod_insert hx,sum_insert hx]
    have hh := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (h x).2)
    have hp := mul_nonneg (h x).1 (Finset.sum_nonneg (s := S) fun i _ => (h i).1)
    linarith

def pairRatio (s a b : ℕ) (x : ℝ) :=
  block s a b x * block s a b (-x) / (block s a b 0)^2

lemma pair_product (s a b : ℕ) (x : ℝ) :
    pairRatio s a b x = ∏ p ∈ range s ×ˢ range a,
      (1 - x^2 / (((p.1+b+1+p.2:ℕ):ℝ)^2)) := by
  rw [pairRatio,block,block,block,← Finset.prod_mul_distrib,← Finset.prod_pow,
    ← Finset.prod_div_distrib,Finset.prod_product]
  apply prod_congr rfl
  intro r _
  rw [← Finset.prod_mul_distrib,← Finset.prod_pow,← Finset.prod_div_distrib]
  apply prod_congr rfl
  intro i _
  rw [zero_add]
  field_simp
  ring

lemma cell_unit {x : ℝ} (hx : |x| < 1) (r b i : ℕ) :
    x^2 / (((r+b+1+i:ℕ):ℝ)^2) ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨by positivity,div_le_one_of_le₀ ?_ (sq_nonneg _)⟩
  have h : |x| ≤ ((r+b+1+i:ℕ):ℝ) := hx.le.trans (by exact_mod_cast (by omega : 1 ≤ r+b+1+i))
  simpa using pow_le_pow_left₀ (abs_nonneg _) h 2

lemma pair_upper (s a b : ℕ) {x : ℝ} (hx : |x| < 1) : pairRatio s a b x ≤ 1 := by
  rw [pair_product]
  exact prod_le_one₀ (fun p _ => sub_nonneg.mpr (cell_unit hx _ _ _).2)
    (fun p _ => sub_le_self _ (cell_unit hx _ _ _).1)

lemma pair_lower (s a : ℕ) {x : ℝ} (hx : |x| < 1) :
    1 - x^2 * weight s a ≤ pairRatio s a 0 x := by
  rw [pair_product]
  refine le_trans ?_ (prod_lower _ _ (fun p => cell_unit hx p.1 0 p.2))
  simp only [weight,Finset.sum_product,Finset.mul_sum,← mul_div_assoc,mul_one,add_zero,le_refl]

end Cells


end Kpz.Profile.Scatter
