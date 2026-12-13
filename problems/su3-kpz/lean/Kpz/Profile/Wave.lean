import Kpz.Transport.BondMeasure
import Kpz.Transport.ClockConsequences
import Kpz.Transport.Limsup

/-!
# The rescaled wave and the current spectrum

The current integral defines the value at zero momentum without a removable
singularity. The Ward identity identifies it with the charge quotient everywhere
else in the Brillouin zone. We retain the two endpoints of the zone and set the
function to zero outside it.
-/
noncomputable section
open Real Matrix MeasureTheory Set Filter
open scoped Topology
namespace Kpz.Profile

open Kpz.Setting Kpz.Rows Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {N p : ℝ}

/-- Current integral on the whole momentum axis, before restricting to a single zone. -/
def currentWave (q : Matrix (Fin d) (Fin d) ℂ) (N p : ℝ) : ℝ :=
  (∫ w, kernT (N^3) w ∂Ik q (p / N^2)) / (2 * N^4)

/-- The rescaled departure divided by the lattice dispersion, including momentum zero. -/
def wave (q : Matrix (Fin d) (Fin d) ℂ) (N p : ℝ) : ℝ :=
  if |p| ≤ π * N^2 then currentWave q N p else 0

/-- Spatial Fourier transform of the colour profile associated with a limiting quotient. -/
def response (G : ℝ → ℝ) (p : ℝ) : ℝ := 1 - p^2 * G p

/-- Uniform convergence of the quotient on the expanding real momentum scale. -/
structure StrongLimit (q : Matrix (Fin d) (Fin d) ℂ) (G : ℝ → ℝ) : Prop where
  continuous : Continuous G
  rate : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ N : ℝ in atTop, ∀ p : ℝ, |wave q N p - G p| ≤ C * N ^ (-c)

lemma currentWave_continuous (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) (N : ℝ) :
    Continuous (currentWave q N) :=
  ((continuous_integral_Ik hH h0 htr (kernB (N^3))).comp
    (continuous_id.div_const (N^2))).div_const _

lemma wave_integrable (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) (N : ℝ) :
    Integrable (wave q N) := by
  have hw : wave q N = (Icc (-(π * N^2)) (π * N^2)).indicator (currentWave q N) := by
    ext p
    simp only [wave, Set.indicator, mem_Icc, abs_le]
  rw [hw, integrable_indicator_iff measurableSet_Icc]
  exact (currentWave_continuous hH h0 htr N).integrableOn_Icc

lemma wave_nonneg (q : Matrix (Fin d) (Fin d) ℂ) (N p : ℝ) : 0 ≤ wave q N p := by
  unfold wave
  split
  · exact div_nonneg (integral_nonneg (kernT_nonneg _)) (by positivity)
  · exact le_rfl

/-- The exact relation at momentum zero fixes the normalization of the second moment. -/
lemma wave_zero (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    (hN : 0 < N) : wave q N 0 = clockMoment q (N^3) / (2 * N^4) := by
  obtain ⟨_, _, hc⟩ := exists_concrete_chainZero hd
  obtain ⟨X, hI, _, hct⟩ := hc q hH h0 htr
  have hx := X.X2_formula (N^3) (by positivity)
  rw [hI, hct] at hx
  rw [wave, abs_zero, ite_eq_left (by positivity), currentWave, zero_div, clockMoment, hx]

lemma chargeCos_bounds (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    (k t : ℝ) : |chargeCos q k t| ≤ 1 := by
  obtain ⟨_, _, hc⟩ := exists_concrete_chain hd
  obtain ⟨X, _, _, hct⟩ := hc q hH h0 htr
  have he : chargeCos q k t = Ckt X k t := by simp only [Ckt, chargeCos, hct]
  rw [he, abs_le]
  constructor <;> linarith [one_sub_Ckt_nonneg X k t, one_sub_Ckt_le_two X k t]

lemma chargeCos_continuous (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0)
    (htr : trace q = 0) (t : ℝ) : Continuous fun k => chargeCos q k t := by
  obtain ⟨_, _, hc⟩ := exists_concrete_chain hd
  obtain ⟨X, _, _, hct⟩ := hc q hH h0 htr
  simpa only [Ckt, chargeCos, hct] using continuous_Ckt X t

lemma departure_bounds (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    (k t : ℝ) : 0 ≤ departure q k t ∧ departure q k t ≤ 2 := by
  change 0 ≤ 1 - chargeCos q k t ∧ 1 - chargeCos q k t ≤ 2
  have h := abs_le.mp (chargeCos_bounds hd hH h0 htr k t)
  constructor <;> linarith

/-- The Ward identity is exact even at zero momentum. -/
lemma departure_currentWave (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    (hN : 0 < N) (p : ℝ) :
    departure q (p / N^2) (N^3) = N^4 * Dk (p / N^2)^2 * currentWave q N p := by
  obtain ⟨_, _, hc⟩ := exists_concrete_chain hd
  obtain ⟨X, hI, _, hct⟩ := hc q hH h0 htr
  have hx := X.one_sub_Ckt_eq_kern (p / N^2) (N^3)
  unfold Ckt at hx
  rw [hI, hct] at hx
  rw [departure, hx, currentWave]
  field_simp

lemma zone_iff (hN : 0 < N) : |p / N^2| ≤ π ↔ |p| ≤ π * N^2 := by
  rw [abs_div, abs_of_pos (sq_pos_of_pos hN), div_le_iff₀ (sq_pos_of_pos hN)]

lemma wave_eq_div (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    (hN : 0 < N) (hp : p ≠ 0) (hz : |p| ≤ π * N^2) :
    wave q N p = departure q (p / N^2) (N^3) / (N^4 * Dk (p / N^2)^2) := by
  have hk := (zone_iff hN).2 hz
  have hD := (mul_pos (div_pos (by norm_num) pi_pos)
    (abs_pos.mpr (div_ne_zero hp (pow_ne_zero 2 hN.ne')))).trans_le (Dk_ge_abs_jordan hk)
  rw [wave, ite_eq_left hz, departure_currentWave hd hH h0 htr hN]
  field_simp

lemma wave_even (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    (hN : 0 < N) : Function.Even (wave q N) := by
  intro p
  by_cases hp : p = 0
  · simp [hp]
  by_cases hz : |p| ≤ π * N^2
  · rw [wave_eq_div hd hH h0 htr hN (neg_ne_zero.mpr hp) (by simpa),
      wave_eq_div hd hH h0 htr hN hp hz]
    simp [Dk, departure, neg_div, neg_mul]
  · simp [wave, hz]

lemma wave_tail (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    (hN : 0 < N) (p : ℝ) : p^2 * wave q N p ≤ 8 := by
  unfold wave
  split
  · rename_i hz
    have hD : |p / N^2| / 2 ≤ Dk (p / N^2) := by
      apply le_trans _ (Dk_ge_abs_jordan ((zone_iff hN).2 hz))
      have hπ : 1/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four])
      linarith only [mul_le_mul_of_nonneg_right hπ (abs_nonneg (p / N^2))]
    have hW : 0 ≤ currentWave q N p := by simpa [wave, hz] using wave_nonneg q N p
    have hD' := pow_le_pow_left₀ (by positivity) hD 2
    rw [div_pow, sq_abs, div_pow] at hD'
    have hu := (departure_bounds hd hH h0 htr (p / N^2) (N^3)).2
    rw [departure_currentWave hd hH h0 htr hN] at hu
    field_simp at hD'
    linarith only [mul_le_mul_of_nonneg_right hD' hW, hu]
  · norm_num

end Kpz.Profile
