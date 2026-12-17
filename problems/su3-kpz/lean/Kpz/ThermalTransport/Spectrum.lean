import Kpz.ThermalTransport.Arcs
import Kpz.Transport.MomentsHigh

/-!
# Spectra of a spin and its current at finite temperature

Both measures are divided by the susceptibility. The static structure
factor need only be bounded, since its dependence on momentum generally
persists at finite temperature. There is no assumption on the total mass
of the current beyond its moment bounds, including the zeroth moment.

The upper estimate of un:eq:arcs controls every inverse current moment
of order below 2/3. Through the Ward identity this bounds every spin
moment above order 4/3. These estimates will also give pointwise upper
bounds at fixed time.
-/

noncomputable section

open Filter Real MeasureTheory Set
open scoped Topology ENNReal

namespace Kpz.ThermalTransport

/-- Regularity and the Ward identity in the normalization of un:eq:laws. -/
structure Spectrum where
  S : ℝ → Measure ℝ
  I : ℝ → Measure ℝ
  finiteS : ∀ k, IsFiniteMeasure (S k)
  finiteI : ∀ k, IsFiniteMeasure (I k)
  ward : ∀ k, (S k).withDensity (fun ω => ENNReal.ofReal (ω ^ 2)) =
    ENNReal.ofReal (Dk k ^ 2) • I k
  spinBound : ∃ B : ℝ, ∀ k, (S k).real univ ≤ B
  currentEven : ∀ n : ℕ, ∃ M : ℝ, ∀ k, Integrable (fun ω : ℝ => |ω|^(2*n)) (I k) ∧
    (∫ ω : ℝ, |ω|^(2*n) ∂I k) ≤ M

namespace Spectrum

attribute [instance] finiteS finiteI

variable (X : Spectrum)

/-- Spectral mass of the current in a closed frequency interval. -/
def currentMass (k w : ℝ) : ℝ := (X.I k).real (Icc (-w) w)

theorem currentBound : ∃ M : ℝ, 0 < M ∧ ∀ k, (X.I k).real univ ≤ M := by
  obtain ⟨M,h⟩ := X.currentEven 0
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right ..), fun k => ?_⟩
  have hm : (X.I k).real univ ≤ M := by simpa using (h k).2
  exact hm.trans (le_max_left ..)

theorem currentMass_nonneg (k w : ℝ) : 0 ≤ X.currentMass k w := measureReal_nonneg

theorem currentMass_mono (k : ℝ) : Monotone (X.currentMass k) :=
  fun _ _ h => measureReal_mono (Icc_subset_Icc (neg_le_neg h) h)

/-- Extend the local upper bound to every positive frequency by the mass bound. -/
theorem currentMass_bound (hA : UpperArc X.currentMass) {a : ℝ} (ha : 0 < a)
    (h : a < 2/3) : ∃ C : ℝ, 0 < C ∧ ∀ k w : ℝ, 0 < w → X.currentMass k w ≤ C * w^a := by
  obtain ⟨C,w₀,hC,h₀,hU⟩ := hA (2/3-a) (by linarith)
  rw [sub_sub_cancel] at hU
  obtain ⟨M,hM,hI⟩ := X.currentBound
  refine ⟨max C (M / w₀^a), hC.trans_le (le_max_left ..), fun k w hw => ?_⟩
  rcases le_total w w₀ with hu | hu
  · exact (hU k w hw hu).trans (mul_le_mul_of_nonneg_right
      (le_max_left ..) (Real.rpow_nonneg hw.le _))
  have hv := Real.rpow_pos_of_pos h₀ a
  calc X.currentMass k w ≤ (X.I k).real univ :=
        measureReal_mono (subset_univ _)
    _ ≤ M := hI k
    _ = M / w₀^a * w₀^a := (div_mul_cancel₀ M hv.ne').symm
    _ ≤ _ := mul_le_mul (le_max_right ..) (Real.rpow_le_rpow h₀.le hu ha.le)
      hv.le (hC.trans_le (le_max_left ..)).le

/-- In particular there is no ballistic atom at any momentum. -/
theorem current_zero (hA : UpperArc X.currentMass) (k : ℝ) : X.I k {0} = 0 := by
  obtain ⟨C,_,hU⟩ := X.currentMass_bound hA (a := 1/3) (by norm_num) (by norm_num)
  have hlim : Tendsto (fun w : ℝ => C * w ^ ((1:ℝ)/3)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuous_rpow_const (q := (1:ℝ)/3) (by norm_num)).continuousAt
      (x := (0:ℝ))
    simpa [Real.zero_rpow (by norm_num : (1:ℝ)/3 ≠ 0)] using
      (h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul C
  have ht : (X.I k).real {0} ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have h : 0 < w := hw
    exact (measureReal_mono (μ := X.I k)
      (show ({0} : Set ℝ) ⊆ Icc (-w) w from singleton_subset_iff.mpr
        ⟨neg_nonpos.mpr h.le, h.le⟩)).trans (hU k w h)
  exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm ht measureReal_nonneg)
    |>.resolve_right (measure_ne_top _ _)

/-- Every real current moment of order greater than $-2/3$ is uniformly bounded. -/
theorem current_power_bound (hA : UpperArc X.currentMass) {r : ℝ} (hr : -(2/3) < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, Integrable (fun ω : ℝ => |ω|^r) (X.I k) ∧
      (∫ ω : ℝ, |ω|^r ∂X.I k) ≤ C := by
  obtain ⟨M,hM,hI⟩ := X.currentBound
  rcases lt_or_ge r 0 with hn | hp
  · let a := (2/3-r)/2
    obtain ⟨C,hC,hU⟩ := X.currentMass_bound hA (a := a)
      (by dsimp [a]; linarith) (by dsimp [a]; linarith)
    obtain ⟨K,hK⟩ := Transport.negative_moment_of_small_ball
      hn (show -r < a by dsimp [a]; linarith) hC.le hM.le
    refine ⟨max K 1, zero_lt_one.trans_le (le_max_right ..), fun k => ?_⟩
    have hI' : X.I k univ ≤ ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (X.I k) univ)]
      exact ENNReal.ofReal_le_ofReal (hI k)
    obtain ⟨hi,hu⟩ := hK (X.I k) hI' (hU k)
    exact ⟨hi,hu.trans (le_max_left ..)⟩
  obtain ⟨n, hn⟩ := exists_nat_ge r
  obtain ⟨B,hB⟩ := X.currentEven n
  have hf (ω : ℝ) : |ω|^r ≤ 1 + |ω|^(2*n) := by
    rcases le_total |ω| 1 with hl | hl
    · exact (Real.rpow_le_one (abs_nonneg ω) hl hp).trans (le_add_of_nonneg_right (by positivity))
    · have hu : r ≤ ((2*n : ℕ):ℝ) := by push_cast; linarith
      have hb := Real.rpow_le_rpow_of_exponent_le hl hu
      rw [Real.rpow_natCast] at hb
      exact hb.trans (le_add_of_nonneg_left (by norm_num))
  refine ⟨max (M+B) 1, zero_lt_one.trans_le (le_max_right ..), fun k => ?_⟩
  obtain ⟨hi,hb⟩ := hB k
  have hm := (integrable_const (1:ℝ) (μ := X.I k)).add hi
  have hi' : Integrable (fun ω : ℝ => |ω|^r) (X.I k) := hm.mono' (by fun_prop)
    (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact hf ω)
  refine ⟨hi', (integral_mono hi' hm hf).trans (le_trans ?_ (le_max_left ..))⟩
  change (∫ ω : ℝ, (1:ℝ) + |ω|^(2*n) ∂X.I k) ≤ M+B
  rw [integral_add (integrable_const _) hi, integral_const, smul_eq_mul, mul_one]
  exact add_le_add (hI k) hb

theorem spin_sq_integrable (k : ℝ) : Integrable (fun ω : ℝ => ω^2) (X.S k) :=
  LaxChain.integrable_sq_of_ward
    (ENNReal.ofReal_toReal (measure_ne_top (X.I k) univ)).symm (X.ward k)

theorem spin_integrable (hA : UpperArc X.currentMass) {p : ℝ} (hp : 0 < p) (k : ℝ) :
    Integrable (fun ω : ℝ => |ω|^p) (X.S k) := by
  rcases le_or_gt p 2 with h | h
  · exact Transport.integrable_freqMoment_le_two hp.le h (X.spin_sq_integrable k)
  obtain ⟨C,_,hC⟩ := X.current_power_bound hA (r := p-2) (by linarith)
  let f := fun x : ℝ => ENNReal.ofReal (x^2)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hw : Integrable (fun x : ℝ => |x|^(p-2)) ((X.S k).withDensity f) := by
    rw [show (X.S k).withDensity f = _ from X.ward k]
    exact (hC k).1.smul_measure ENNReal.ofReal_ne_top
  have hh := (integrable_withDensity_iff_integrable_smul' hf
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hw
  apply hh.congr
  refine ae_of_all _ fun x => ?_
  change (ENNReal.ofReal (x^2)).toReal • |x|^(p-2) = |x|^p
  rw [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
  rcases eq_or_ne x 0 with rfl | hn
  · simp [Real.zero_rpow hp.ne']
  rw [← sq_abs x, ← Real.rpow_two, ← Real.rpow_add (abs_pos.mpr hn)]
  ring_nf

/-- Above the critical order the second power of momentum is an upper bound,
including at a possible thermal cancellation. -/
theorem spin_above_critical (hA : UpperArc X.currentMass) {p : ℝ} (hp : 4/3 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, Transport.freqMoment (X.S k) p ≤ C * k^2 := by
  obtain ⟨C,hC,h⟩ := X.current_power_bound hA (r := p-2) (by linarith)
  refine ⟨C,hC, fun k => ?_⟩
  rw [Transport.freqMoment_of_ward (X.ward k) (by linarith : 0 < p), mul_comm]
  exact mul_le_mul (h k).2 (Dk_sq_le k) (sq_nonneg _) hC.le

end Spectrum
end Kpz.ThermalTransport
