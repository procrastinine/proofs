module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# A logarithmic estimate for two oblique factors

Assume each factor has a quadratic tail and the joint tail is
bounded by the product of the two tails times a loss `H`. Grouping
the two dyadic scales by their difference gives an integrable
geometric series. The sum over the smaller scale grows only as
`1 + log H`. Thus a polynomial loss near the diagonal still gives
a locally integrable logarithm.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Kpz.Profile.PhaseWord

open scoped ENNReal

namespace Dyadic

private def gain (H : ℝ) (k : ℕ) := min 1 (H * (1/4:ℝ)^k)

private lemma gain_pos {H : ℝ} (hh : 1 ≤ H) (k : ℕ) : 0 ≤ gain H k := by
  have := zero_le_one.trans hh
  exact le_min zero_le_one (by positivity)

private lemma gain_sum {H : ℝ} (hh : 1 ≤ H) :
    Summable (gain H) ∧ ∑' k, gain H k ≤ 3 + Real.log H / Real.log 4 := by
  have hg := hasSum_geometric_of_lt_one (r := (1/4:ℝ)) (by norm_num) (by norm_num)
  have hi : Summable (gain H) :=
    .of_nonneg_of_le (gain_pos hh) (fun _ => min_le_right _ _) (hg.summable.mul_left H)
  refine ⟨hi,?_⟩
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near hh (show (1:ℝ) < 4 by norm_num)
  have he : (n:ℝ) ≤ Real.log H / Real.log 4 := by
    rw [le_div_iff₀ (Real.log_pos (by norm_num)), ← Real.log_pow]
    exact Real.log_le_log (by positivity) hn
  have hlo : (∑ k ∈ Finset.range (n+1), gain H k) ≤ (n:ℝ)+1 := by
    have h := Finset.sum_le_sum (s := Finset.range (n+1))
      (fun k _ => (min_le_left _ _ : gain H k ≤ 1))
    simpa [gain] using h
  have hhi : (∑' k, gain H (k+(n+1))) ≤ (1-(1/4:ℝ))⁻¹ := by
    rw [← hg.tsum_eq]
    refine ((summable_nat_add_iff _).mpr hi).tsum_le_tsum ?_ hg.summable
    intro k
    refine (min_le_right _ _).trans ?_
    rw [pow_add,mul_left_comm,one_div,inv_pow]
    apply mul_le_of_le_one_right (by positivity)
    rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact hn'.le
  rw [← hi.sum_add_tsum_nat_add (n+1)]
  linarith only [he,hlo,hhi]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {X Y : Ω → ℝ} {C H : ℝ}

private def event (X Y : Ω → ℝ) (j k : ℕ) : Set Ω :=
  {ω | 2^(j+k) ≤ X ω ∧ 2^k ≤ Y ω} ∪ {ω | 2^(j+k) ≤ Y ω ∧ 2^k ≤ X ω}

private def shell (X Y : Ω → ℝ) (j k : ℕ) : Ω → ℝ≥0∞ :=
  (event X Y j k).indicator (fun _ => ENNReal.ofReal (4 * 2^(j+k) * 2^k))

private lemma measurable_event (hx : Measurable X) (hy : Measurable Y) (j k : ℕ) :
    MeasurableSet (event X Y j k) :=
  ((measurableSet_le measurable_const hx).inter
    (measurableSet_le measurable_const hy)).union
    ((measurableSet_le measurable_const hy).inter (measurableSet_le measurable_const hx))

omit [MeasurableSpace Ω] in
private lemma shell_cover {ω : Ω} (hx : 1 ≤ X ω) (hy : 1 ≤ Y ω) :
    ENNReal.ofReal (X ω * Y ω) ≤ ∑' p : ℕ × ℕ, shell X Y p.1 p.2 ω := by
  obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near hx (show (1:ℝ) < 2 by norm_num)
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near hy (show (1:ℝ) < 2 by norm_num)
  have hb : X ω * Y ω ≤ 4 * 2^m * 2^n := by
    refine (mul_le_mul hm'.le hn'.le (zero_le_one.trans hy) (by positivity)).trans_eq ?_
    rw [pow_succ,pow_succ]
    ring
  rcases le_total n m with h|h
  · have hω : ω ∈ event X Y (m-n) n := Or.inl ⟨by rwa [Nat.sub_add_cancel h],hn⟩
    refine le_trans ?_ (le_tsum (fun p : ℕ × ℕ => shell X Y p.1 p.2 ω) (m-n,n))
    simp only [shell,indicator_of_mem hω,Nat.sub_add_cancel h]
    exact ENNReal.ofReal_le_ofReal hb
  · have hω : ω ∈ event X Y (n-m) m := Or.inr ⟨by rwa [Nat.sub_add_cancel h],hm⟩
    refine le_trans ?_ (le_tsum (fun p : ℕ × ℕ => shell X Y p.1 p.2 ω) (n-m,m))
    simp only [shell,indicator_of_mem hω,Nat.sub_add_cancel h]
    exact ENNReal.ofReal_le_ofReal (hb.trans_eq (by ring))

private lemma shell_bound (hx : Measurable X) (hy : Measurable Y)
    (hc : 0 ≤ C)
    (hX : ∀ u : ℝ, 1 ≤ u → μ.real {ω | u ≤ X ω} ≤ C * u⁻¹^2)
    (hY : ∀ u : ℝ, 1 ≤ u → μ.real {ω | u ≤ Y ω} ≤ C * u⁻¹^2)
    (hXY : ∀ u v : ℝ, 1 ≤ u → 1 ≤ v →
      μ.real {ω | u ≤ X ω ∧ v ≤ Y ω} ≤ C * H * u⁻¹^2 * v⁻¹^2)
    (j k : ℕ) :
    (∫⁻ ω, shell X Y j k ω ∂μ) ≤ ENNReal.ofReal (8*C*(1/2:ℝ)^j * gain H k) := by
  let u := (2:ℝ)^(j+k)
  let v := (2:ℝ)^k
  have hu : 1 ≤ u := one_le_pow₀ (by norm_num)
  have hv : 1 ≤ v := one_le_pow₀ (by norm_num)
  have he₁ : μ.real (event X Y j k) ≤ 2 * (C * u⁻¹^2) := by
    rw [two_mul]
    refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
    · exact (measureReal_mono (s₁ := {ω | u ≤ X ω ∧ v ≤ Y ω}) fun _ h => h.1).trans (hX u hu)
    · exact (measureReal_mono (s₁ := {ω | u ≤ Y ω ∧ v ≤ X ω}) fun _ h => h.1).trans (hY u hu)
  have he₂ : μ.real (event X Y j k) ≤ 2 * (C * H * u⁻¹^2 * v⁻¹^2) := by
    rw [two_mul]
    refine (measureReal_union_le _ _).trans (add_le_add (hXY u v hu hv) ?_)
    exact ((measureReal_mono (fun _ h => And.symm h)).trans (hXY v u hv hu)).trans_eq (by ring)
  rw [shell,lintegral_indicator_const (measurable_event hx hy j k),
    ← ofReal_measureReal (measure_ne_top _ _),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [gain,mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ((mul_le_mul_of_nonneg_left he₁ (by positivity)).trans_eq ?_)
    ((mul_le_mul_of_nonneg_left he₂ (by positivity)).trans_eq ?_)
  · unfold u
    rw [pow_add,one_div,inv_pow (2:ℝ) j]
    field_simp
    ring
  · unfold u v
    rw [pow_add,one_div,one_div,inv_pow (2:ℝ) j,inv_pow (4:ℝ),show (4:ℝ)^k = (2^k)^2 by
      rw [← pow_mul,mul_comm, pow_mul]; norm_num]
    field_simp
    ring

private lemma double_sum (hc : 0 ≤ C) (hh : 1 ≤ H) :
    (∑' j : ℕ, ∑' k : ℕ, ENNReal.ofReal (8*C*(1/2:ℝ)^j * gain H k)) ≤
      ENNReal.ofReal (16*C*(3 + Real.log H / Real.log 4)) := by
  have hgeo := hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
  have hi := gain_sum hh
  let L := 3 + Real.log H / Real.log 4
  have hl : 0 ≤ L := by
    have h₁ := Real.log_nonneg hh
    have h₂ := Real.log_pos (show (1:ℝ) < 4 by norm_num)
    unfold L
    positivity
  calc
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (8*C*(1/2:ℝ)^j * L) := by
      refine tsum_le_tsum fun j => ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg
        (by positivity : 0 ≤ 8*C*(1/2:ℝ)^j) (gain_pos hh k)) (hi.1.mul_left _),tsum_mul_left]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hi.2 (by positivity))
    _ = _ := by
      have hg := (hgeo.mul_left (8*C)).mul_right L
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hg.summable,hg.tsum_eq]
      unfold L
      congr 1
      ring

/-- A product loss `H` in the estimate of joint tails only contributes
a logarithm to the first moment. The marginal laws need not be identical. -/
theorem pair_estimate (hx : Measurable X) (hy : Measurable Y)
    (hx₁ : ∀ᵐ ω ∂μ, 1 ≤ X ω) (hy₁ : ∀ᵐ ω ∂μ, 1 ≤ Y ω)
    (hc : 0 ≤ C) (hh : 1 ≤ H)
    (hX : ∀ u : ℝ, 1 ≤ u → μ.real {ω | u ≤ X ω} ≤ C * u⁻¹^2)
    (hY : ∀ u : ℝ, 1 ≤ u → μ.real {ω | u ≤ Y ω} ≤ C * u⁻¹^2)
    (hXY : ∀ u v : ℝ, 1 ≤ u → 1 ≤ v →
      μ.real {ω | u ≤ X ω ∧ v ≤ Y ω} ≤ C * H * u⁻¹^2 * v⁻¹^2) :
    Integrable (fun ω => X ω * Y ω) μ ∧
      (∫ ω, X ω * Y ω ∂μ) ≤ 16*C*(3 + Real.log H / Real.log 4) := by
  have he : (∫⁻ ω, ENNReal.ofReal (X ω * Y ω) ∂μ) ≤
      ENNReal.ofReal (16*C*(3 + Real.log H / Real.log 4)) := by
    refine (lintegral_mono_ae (f := fun ω => ENNReal.ofReal (X ω * Y ω))
      (g := fun ω => ∑' p : ℕ × ℕ, shell X Y p.1 p.2 ω) ?_).trans ?_
    · filter_upwards [hx₁,hy₁] with ω ha hb
      exact shell_cover ha hb
    rw [lintegral_tsum (f := fun p : ℕ × ℕ => shell X Y p.1 p.2) (fun p : ℕ × ℕ =>
      (measurable_const.indicator (measurable_event hx hy p.1 p.2)).aemeasurable),
      tsum_prod']
    exact (tsum_le_tsum fun j => tsum_le_tsum fun k => shell_bound hx hy hc hX hY hXY j k).trans
      (double_sum hc hh)
  have hpos : 0 ≤ᵐ[μ] fun ω => X ω * Y ω := by
    filter_upwards [hx₁,hy₁] with ω ha hb
    exact mul_nonneg (zero_le_one.trans ha) (zero_le_one.trans hb)
  have hi : Integrable (fun ω => X ω * Y ω) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (hx.mul hy).aestronglyMeasurable hpos).mp
    ((lt_of_le_of_lt he ENNReal.ofReal_lt_top).ne)
  refine ⟨hi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hpos] at he
  have h₁ := Real.log_nonneg hh
  have h₂ := Real.log_pos (show (1:ℝ) < 4 by norm_num)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he

theorem log_estimate (hx : Measurable X) (hy : Measurable Y)
    (hx₁ : ∀ᵐ ω ∂μ, 1 ≤ X ω) (hy₁ : ∀ᵐ ω ∂μ, 1 ≤ Y ω)
    (hc : 0 ≤ C) {r : ℝ} (b : ℕ)
    (hX : ∀ u : ℝ, 1 ≤ u → μ.real {ω | u ≤ X ω} ≤ C * u⁻¹^2)
    (hY : ∀ u : ℝ, 1 ≤ u → μ.real {ω | u ≤ Y ω} ≤ C * u⁻¹^2)
    (hXY : ∀ u v : ℝ, 1 ≤ u → 1 ≤ v →
      μ.real {ω | u ≤ X ω ∧ v ≤ Y ω} ≤ C * (max 1 r⁻¹)^b * u⁻¹^2 * v⁻¹^2) :
    Integrable (fun ω => X ω * Y ω) μ ∧
      (∫ ω, X ω * Y ω ∂μ) ≤ 16*C*(3+b / Real.log 4)*(1 + |Real.log r|) := by
  have h := pair_estimate hx hy hx₁ hy₁ hc (one_le_pow₀ (le_max_left _ _)) hX hY hXY
  refine ⟨h.1,h.2.trans ?_⟩
  rw [mul_assoc (16*C),Real.log_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hg : Real.log (max 1 r⁻¹) ≤ |Real.log r| := by
    rcases le_total 1 r⁻¹ with hv|hv
    · rw [max_eq_right hv,Real.log_inv]
      exact neg_le_abs _
    · rw [max_eq_left hv,Real.log_one]
      exact abs_nonneg _
  have hl := Real.log_pos (show (1:ℝ) < 4 by norm_num)
  have hd : 0 ≤ (b:ℝ)/Real.log 4 := by positivity
  rw [mul_div_right_comm]
  linarith only [mul_le_mul_of_nonneg_left hg hd,hd,abs_nonneg (Real.log r)]

end Dyadic

end Kpz.Profile.PhaseWord
