module

public import Mbl.Limits.CutBudget
public import Mbl.Limits.LocalSpectrumRadius
public import Mathlib.Analysis.PSeries

/-!
# Pairing the scale with its spatial search annulus

At length 2n the success estimate per trial is exp(−ηgn). Testing a
multiple of log(2n) exp(ηgn) intervals gives a failure bound summable
over n. All tests fit between the distances R and 2R when the first
test starts at distance R.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open MeasureTheory Filter
open scoped Topology ENNReal

namespace Slow

open CutScale

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g η : ℝ} {s : ℕ → ℕ → Set Ω}

/-- A fixed multiplier, chosen so that both the inverse-square
bound in n and the exponential tail in m hold simultaneously. -/
def width : ℝ := 2 + (Real.log 2)⁻¹

lemma width_ge : 2 ≤ width := le_add_of_nonneg_right
  (inv_nonneg.mpr (Real.log_nonneg (by norm_num)))

lemma width_pos : 0 < width := (by norm_num : (0 : ℝ) < 2).trans_le width_ge

/-- Number of tests of length 2n in one search. -/
def tests (g η : ℝ) (m n : ℕ) :=
  search (η*g) (width * m * Real.log (2*n) / n) n

theorem tests_fit (g η : ℝ) (m : ℕ) {n : ℕ} (hn : 3 ≤ n) :
    (tests g η m n : ℝ) * (2*n) ≤ radius g η (2*width*m) n := by
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hp := zero_lt_one.trans_le hn₁
  have hw := width_pos
  have hl : 0 ≤ Real.log (2*n) := Real.log_nonneg (by linarith)
  have ht : (tests g η m n : ℝ) ≤
      width * m * Real.log (2*n) / n * n * Real.exp ((η*g)*n) :=
    Nat.floor_le (by positivity)
  rw [div_mul_cancel₀ _ hp.ne'] at ht
  refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 2*(n : ℝ))).trans ?_
  refine le_trans ?_ (Nat.le_ceil (2*width*m * size g η n))
  unfold size
  exact le_of_eq (by ring)

private lemma exponent_gain {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) :
    (m : ℝ) + 2 * Real.log n ≤ width * m * Real.log (2*n) := by
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hd := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hl : Real.log 2 ≤ Real.log (2*n) := Real.log_le_log (by norm_num) (by linarith)
  have hq : Real.log n ≤ Real.log (2*n) := Real.log_le_log (by positivity) (by linarith)
  have h₁ := mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ (Real.log 2)⁻¹ * (m : ℝ))
  rw [mul_right_comm, inv_mul_cancel₀ hd.ne',one_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_right hm₁ (hd.le.trans hl)
  unfold width
  linarith

private theorem one_length (hg : 0 < g) (hη : 0 < η)
    (hfail : ∀ n, 3 ≤ n → ∀ j, P.real (miss s n (j+1)) ≤
      (1 - Real.exp (-(η*g)*n)) * P.real (miss s n j))
    {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) :
    P.real (miss s n (tests g η m n)) ≤ Real.exp (1-(m : ℝ)) * ((n : ℝ)^2)⁻¹ := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have he := search_bound (u := width * m * Real.log (2*n) / n)
    (mul_pos hη hg) hfail hn
  rw [div_mul_cancel₀ _ hp.ne'] at he
  have hh : ((n : ℝ)^2)⁻¹ = Real.exp (-(2 * Real.log n)) := by
    rw [Real.exp_neg,two_mul,Real.exp_add,Real.exp_log hp,sq]
  rw [hh,← Real.exp_add]
  exact he.trans (Real.exp_le_exp.mpr (by linarith [exponent_gain hm hn]))

/-- For one search budget, a failure at some scale at one end of the chain. -/
def blocked (s : ℕ → ℕ → Set Ω) (g η : ℝ) (m : ℕ) : Set Ω :=
  ⋃ n : ℕ, if 3 ≤ n then miss s n (tests g η m n) else ∅

theorem blocked_measurable (hs : ∀ n j, MeasurableSet (s n j)) (g η : ℝ) (m : ℕ) :
    MeasurableSet (blocked s g η m) := by
  apply MeasurableSet.iUnion
  intro n
  split
  · simp only [miss, Set.ofPred_forall, ← Set.compl_ofPred, Set.ofPred_mem_eq]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hs n j).compl
  exact MeasurableSet.empty

theorem blocked_bound (hg : 0 < g) (hη : 0 < η)
    (hfail : ∀ n, 3 ≤ n → ∀ j, P.real (miss s n (j+1)) ≤
      (1 - Real.exp (-(η*g)*n)) * P.real (miss s n j))
    {m : ℕ} (hm : 1 ≤ m) :
    P.real (blocked s g η m) ≤ Real.exp (1-(m : ℝ)) * ∑' n : ℕ, ((n : ℝ)^2)⁻¹ := by
  let E (n : ℕ) := if 3 ≤ n then miss s n (tests g η m n) else ∅
  have he (n : ℕ) : P.real (E n) ≤ Real.exp (1-(m : ℝ)) * ((n : ℝ)^2)⁻¹ := by
    unfold E
    split
    · exact one_length hg hη hfail hm ‹_›
    rw [measureReal_empty]
    positivity
  have hu (n : ℕ) : P (E n) ≤ ENNReal.ofReal (Real.exp (1-(m : ℝ)) * ((n : ℝ)^2)⁻¹) := by
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      ENNReal.ofReal_le_ofReal (he n)
  have hs := Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)
  have ht := (measure_iUnion_le E).trans (tsum_le_tsum hu)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    (hs.mul_left (Real.exp (1-(m : ℝ)))), tsum_mul_left] at ht
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le
      (tsum_nonneg (fun _ => by positivity))))

end Slow

end Mbl.Limits
