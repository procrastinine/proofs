import Kpz.Profile.WaveBuffer
import Kpz.Rows.SymGate
import Kpz.Rows.Finite.Absorb

/-!
# The cost of localization in a window of widths

At a fixed rapidity one can give every row in the width window the
same buffer. The fourth power of the rapidity in this choice is important
because the signed weights decay with the fifth power. Integrating over
the rapidity interval will therefore cost a single logarithm.
-/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology NNReal
namespace Kpz.Profile
open Kpz.Rows Kpz.Lax

/-- Localization length, up to a constant depending only on d. -/
def rowSpan (s : ℕ) (u : ℝ) := Lsec s * (1+u^2/W0 s)^2

lemma rowSpan_pos (s : ℕ) (u : ℝ) : 0 < rowSpan s u := by
  have := W0_pos s
  have h := log_pos (show 1 < 2+(s:ℝ) by linarith [(Nat.cast_nonneg (α := ℝ) s)])
  unfold rowSpan Lsec
  positivity

lemma rowSpan_eq (s : ℕ) (u : ℝ) :
    rowSpan s u = (((s:ℝ)+1)^2+4*u^2)^2 / ((s:ℝ)+1)^2 * log (2+s) := by
  unfold rowSpan Lsec W0
  field_simp

variable {A α M N U u : ℝ} {s : ℕ}

lemma rowSpan_le (hm : 1 ≤ M) (hn : M ≤ N) (hs : M ≤ s+1) (hs' : (s:ℝ)+1 ≤ 3*M)
    (u : ℝ) : rowSpan s u ≤ 162*((M+|u|)^4/M^2)*log (2*N) := by
  have hm₀ := zero_lt_one.trans_le hm
  have hn₀ := hm₀.trans_le hn
  have hu : ((s:ℝ)+1)^2+4*u^2 ≤ 9*(M+|u|)^2 := by
    nlinarith only [pow_le_pow_left₀ (by positivity) hs' 2,sq_abs u,
      mul_nonneg hm₀.le (abs_nonneg u),sq_nonneg u]
  have hl : log (2+s) ≤ 2*log (2*N) := by
    rw [show 2*log (2*N) = log ((2*N)^2) by rw [log_pow]; norm_num]
    apply log_le_log (by positivity)
    nlinarith [hm.trans hn]
  rw [rowSpan_eq]
  calc
    _ ≤ (9*(M+|u|)^2)^2/M^2*(2*log (2*N)) := by
      have := log_pos (show 1 < 2+(s:ℝ) by linarith [(Nat.cast_nonneg (α := ℝ) s)])
      gcongr
    _ = _ := by ring

/-- A single function of rapidity covers all the widths. -/
def rowBudget (A M N u : ℝ) : ℕ :=
  ⌈50000*A*((M+|u|)^4/M^2)*log (2*N)^2⌉₊

lemma measurable_rowBudget (A M N : ℝ) : Measurable (rowBudget A M N) := by
  unfold rowBudget
  fun_prop

lemma rowBudget_pos (ha : 1 ≤ A) (hm : 1 ≤ M) (hl : 1 ≤ log (2*N)) (u : ℝ) :
    0 < rowBudget A M N u := by
  unfold rowBudget
  exact Nat.ceil_pos.mpr (by positivity)

lemma rowBudget_lower (ha : 1 ≤ A) (hm : 1 ≤ M) (hn : M ≤ N) (hl : 1 ≤ log (2*N))
    (hs : M ≤ s+1) (hs' : (s:ℝ)+1 ≤ 3*M) (u : ℝ) :
    300*(A*rowSpan s u)*log (2*N) ≤ (rowBudget A M N u:ℝ) := by
  refine le_trans ?_ (Nat.le_ceil _)
  calc
    _ ≤ 300*(A*(162*((M+|u|)^4/M^2)*log (2*N)))*log (2*N) := by
      gcongr
      exact rowSpan_le hm hn hs hs' u
    _ = 48600*A*((M+|u|)^4/M^2)*log (2*N)^2 := by ring
    _ ≤ _ := by gcongr; norm_num

lemma rowBudget_upper (hm : 1 ≤ M) (hl : 1 ≤ log (2*N)) (ha : 1 ≤ A) (u : ℝ) :
    (rowBudget A M N u:ℝ) ≤ (50000*A+1)*((M+|u|)^4/M^2)*log (2*N)^2 := by
  have ht : 1 ≤ (M+|u|)^4/M^2 := by
    rw [one_le_div (by positivity)]
    exact (pow_le_pow_right₀ hm (by norm_num : 2 ≤ 4)).trans
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (abs_nonneg u)) _)
  apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ 50000*A*((M+|u|)^4/M^2)*log (2*N)^2)).le.trans
  linarith only [one_le_mul_of_one_le_of_one_le ht (one_le_pow₀ hl (n := 2))]

/-- A common upper bound for the three constants in the local comparison. -/
def budgetConstant (A : ℝ) := 16*(50000*A+1)*A

lemma budgetConstant_ge (ha : 1 ≤ A) : A ≤ budgetConstant A :=
  le_mul_of_one_le_left (by positivity) (by linarith)

lemma rowBudget_single (ha : 1 ≤ A) (hm : 1 ≤ M) (hl : 1 ≤ log (2*N))
    (hu : |u| ≤ U) (hmu : M ≤ U) (hn : 1 ≤ N)
    (hm' : M = N^(1-α)) (hu' : U = N^(1-α/3)) :
    (rowBudget A M N u:ℝ) ≤ singleBuffer (budgetConstant A) α N := by
  have hn₀ := zero_lt_one.trans_le hn
  have hscale : U^4/M^2 = N^(2+2*α/3) := by
    rw [hm',hu',← Real.rpow_mul_natCast hn₀.le,← Real.rpow_mul_natCast hn₀.le,
      ← Real.rpow_sub hn₀]
    congr 1
    norm_num
    ring
  refine (rowBudget_upper hm hl ha u).trans ?_
  unfold singleBuffer budgetConstant
  calc
    _ ≤ (50000*A+1)*((2*U)^4/M^2)*log (2*N)^2 := by gcongr; linarith
    _ = 16*(50000*A+1)*log (2*N)^2*(U^4/M^2) := by ring
    _ ≤ 16*(50000*A+1)*A*log (2*N)^2*(U^4/M^2) := by
      have := le_mul_of_one_le_right (by positivity : 0 ≤ 16*(50000*A+1)) ha
      gcongr
    _ = _ := by rw [hscale]

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
variable {r : ℝ≥0} {v : X → ℝ}

/-- Domination of the absolute rapidity distribution after summing over
heights and widths. The test variable y is M+|u|. -/
def CutoffIntensity (r : ℝ≥0) (ν : Measure X) (v : X → ℝ) (A M U N : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → (∀ y ∈ Icc M (M+U), 0 ≤ f y) →
    (r:ℝ)*(∫ x, f (M+|v x|) ∂ν) ≤ A*N^3*M*(∫ y in M..M+U, f y / y^5)

omit [IsProbabilityMeasure ν] in
lemma CutoffIntensity.fourth (hi : CutoffIntensity r ν v A M U N)
    (ha : 1 ≤ A) (hm : 1 ≤ M) (hmu : M ≤ U) (hu : U ≤ N) :
    (r:ℝ)*(∫ x, (M+|v x|)^4 ∂ν) ≤ A*N^3*M*log (2*N) := by
  have hm₀ := zero_lt_one.trans_le hm
  have hu₀ := hm₀.trans_le hmu
  have hn₀ := hu₀.trans_le hu
  have h := hi (fun y => y^4) (by fun_prop) (fun _ _ => by positivity)
  have he (y : ℝ) : y^4/y^5 = y⁻¹ := by
    by_cases hy : y = 0
    · simp [hy]
    field_simp
  simp_rw [he] at h
  rw [integral_inv_of_pos hm₀ (by positivity)] at h
  refine h.trans (mul_le_mul_of_nonneg_left (log_le_log (by positivity) ?_) (by positivity))
  rw [div_le_iff₀ hm₀]
  nlinarith

theorem CutoffIntensity.rowBudget_mean (hi : CutoffIntensity r ν v A M U N)
    (ha : 1 ≤ A) (hm : 1 ≤ M) (hl : 1 ≤ log (2*N)) (hv : Measurable v)
    (hU : ∀ x, |v x| ≤ U) (hmu : M ≤ U) (hu : U ≤ N) (hm' : M = N^(1-α)) :
    (r:ℝ)*(∫ x, (rowBudget A M N (v x):ℝ) ∂ν) ≤ meanBuffer (budgetConstant A) α N := by
  have hm₀ := zero_lt_one.trans_le hm
  have hn₀ := (hm₀.trans_le hmu).trans_le hu
  let D := (50000*A+1)/M^2 * log (2*N)^2
  have hD : 0 ≤ D := by unfold D; positivity
  have hdom (x) : |(rowBudget A M N (v x):ℝ)| ≤ D*(M+|v x|)^4 := by
    rw [abs_of_nonneg (by positivity)]
    apply (rowBudget_upper hm hl ha _).trans_eq
    unfold D
    ring
  have hi₁ : Integrable (fun x => (M+|v x|)^4) ν := by
    refine (integrable_const ((M+U)^4)).mono' (by fun_prop) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    exact hU x
  have hi₂ := hi₁.const_mul D
  have hi₃ : Integrable (fun x => (rowBudget A M N (v x):ℝ)) ν := by
    have hb : Measurable (fun x => rowBudget A M N (v x)) := (measurable_rowBudget _ _ _).comp hv
    have hc : Measurable (fun n : ℕ => (n:ℝ)) := measurable_of_countable _
    refine hi₂.mono' (hc.comp hb).aestronglyMeasurable ?_
    exact .of_forall fun x => by rw [Real.norm_eq_abs]; exact hdom x
  have hi₄ := integral_mono hi₃ hi₂ fun x => (le_abs_self _).trans (hdom x)
  rw [integral_const_mul] at hi₄
  refine (mul_le_mul_of_nonneg_left hi₄ (NNReal.coe_nonneg _)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (hi.fourth ha hm hmu hu) hD).trans ?_
  have he : N^3/M = N^(2+α) := by
    rw [hm',← Real.rpow_natCast,← Real.rpow_sub hn₀]
    congr 1
    norm_num
    ring
  calc
    _ = (50000*A+1)*A*log (2*N)^3*(N^3/M) := by unfold D; field_simp
    _ = (50000*A+1)*A*log (2*N)^3*N^(2+α) := by rw [he]
    _ ≤ _ := by
      unfold meanBuffer budgetConstant
      gcongr
      nlinarith

end Kpz.Profile
