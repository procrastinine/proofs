import Kpz.Profile.WavePhaseKernel
import Kpz.Profile.WavePhaseLaw
import Kpz.Profile.WavePhaseLog

/-!
# Two coupled lines

Weight two independent invariant lines by their two-point density.
The resulting law has invariant marginals and a bounded density away
from coincident spectral points. A logarithmic bound for products of
inverse overlaps follows even if the two test lines coincide.
-/

noncomputable section

open Matrix MeasureTheory Kpz.Lax Filter
open scoped Matrix.Norms.L2Operator ComplexConjugate Topology

namespace Kpz.Profile.PhaseWord

open Scatter
open scoped ENNReal

variable {d : ℕ} [NeZero d] {a : ℝ}

def pairDensity (d : ℕ) (a : ℝ) (p : Plane (Fin d) × Plane (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (pairKernel (d-1) a (overlap p.1 p.2))

def pairLaw (d : ℕ) [NeZero d] (a : ℝ) : Measure (Plane (Fin d) × Plane (Fin d)) :=
  let μ := orbitLaw (firstLine d)
  (μ.prod μ).withDensity (pairDensity d a)

omit [NeZero d] in
lemma pairDensity_measurable (d : ℕ) (a : ℝ) : Measurable (pairDensity d a) :=
  ((kernel_measurable (d-1) a).comp (continuous_overlap (d := d)).measurable).ennreal_ofReal

lemma pairDensity_mass (hd : 2 ≤ d) (ha : a ∈ Set.Ioc (0:ℝ) 1)
    {Q : Plane (Fin d)} (hQ : Q ∈ orbit (firstLine d)) :
    (∫⁻ P, pairDensity d a (P,Q) ∂orbitLaw (firstLine d)) = 1 :=
  kernel_mass ha (overlap_continuous Q).measurable (overlap_interval hQ)
    (overlap_moment hd hQ)

theorem pairLaw_fst (hd : 2 ≤ d) (ha : a ∈ Set.Ioc (0:ℝ) 1) :
    MeasurePreserving Prod.fst (pairLaw d a) (orbitLaw (firstLine d)) := by
  apply density_fst (pairDensity_measurable d a)
  filter_upwards [orbitLaw_supported (firstLine d)] with P hP
  refine (lintegral_congr_ae ?_).trans (pairDensity_mass hd ha hP)
  exact ae_of_all _ fun Q => by simp only [pairDensity,overlap_comm P Q]

theorem pairLaw_snd (hd : 2 ≤ d) (ha : a ∈ Set.Ioc (0:ℝ) 1) :
    MeasurePreserving Prod.snd (pairLaw d a) (orbitLaw (firstLine d)) := by
  apply density_snd (pairDensity_measurable d a)
  filter_upwards [orbitLaw_supported (firstLine d)] with Q hQ
  exact pairDensity_mass hd ha hQ

theorem pairLaw_prob (hd : 2 ≤ d) (ha : a ∈ Set.Ioc (0:ℝ) 1) :
    IsProbabilityMeasure (pairLaw d a) := by
  rw [← Measure.isProbabilityMeasure_map_iff (f := Prod.fst) measurable_fst.aemeasurable,
    (pairLaw_fst hd ha).map_eq]
  infer_instance

theorem pairLaw_bound (d : ℕ) [NeZero d] (ha : a ∈ Set.Ioc (0:ℝ) 1) :
    pairLaw d a ≤ ENNReal.ofReal (a⁻¹^(d-1)) •
      (orbitLaw (firstLine d)).prod (orbitLaw (firstLine d)) := by
  rw [pairLaw,← withDensity_const]
  apply withDensity_mono
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (orbitLaw_supported (firstLine d)),
    Measure.quasiMeasurePreserving_snd.ae (orbitLaw_supported (firstLine d))] with p hp hq
  exact ENNReal.ofReal_le_ofReal (kernel_bound (d-1) ha
    ⟨overlap_nonneg hp hq,overlap_le_one hp hq⟩)

theorem pairLaw_bound_real (d : ℕ) [NeZero d] (ha : a ∈ Set.Ioc (0:ℝ) 1)
    (s t : Set (Plane (Fin d))) :
    (pairLaw d a).real (s ×ˢ t) ≤
      a⁻¹^(d-1) * ((orbitLaw (firstLine d)).real s * (orbitLaw (firstLine d)).real t) := by
  have he := pairLaw_bound d ha (s ×ˢ t)
  rw [_root_.smul_apply,smul_eq_mul,Measure.prod_prod] at he
  have hp := ha.1
  have hh := ENNReal.toReal_mono (by finiteness) he
  rwa [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hh

omit [NeZero d] in
lemma cost_measurable (P : Plane (Fin d)) :
    Measurable fun Q => cost (overlap Q P) :=
  (overlap_continuous P).measurable.sqrt.inv

lemma line_cost_one (hd : 2 ≤ d) {P : Plane (Fin d)} (hp : P ∈ orbit (firstLine d)) :
    ∀ᵐ Q ∂orbitLaw (firstLine d), 1 ≤ cost (overlap Q P) := by
  filter_upwards [line_overlap_positive hd hp,overlap_interval hp] with Q hQ h
  exact (one_le_inv₀ (Real.sqrt_pos.mpr hQ)).mpr (Real.sqrt_le_one.mpr h.2)

/-- The test lines can be any fixed pair, including the same line twice.
In particular this estimate remains uniform under changes of the past. -/
theorem pair_cost (hd : 2 ≤ d) (ha : a ∈ Set.Ioc (0:ℝ) 1)
    {P P' : Plane (Fin d)} (hp : P ∈ orbit (firstLine d)) (hp' : P' ∈ orbit (firstLine d)) :
    let f := fun Q : Plane (Fin d) × Plane (Fin d) =>
      cost (overlap Q.1 P) * cost (overlap Q.2 P')
    Integrable f (pairLaw d a) ∧
      (∫ Q, f Q ∂pairLaw d a) ≤
        16*(4*((d:ℝ)-1))^2*(3 + (d-1:ℕ) * |Real.log a| / Real.log 4) := by
  let := pairLaw_prob hd ha
  have hm := pairLaw_fst hd ha
  have hm' := pairLaw_snd hd ha
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hc : 1 ≤ 4*((d:ℝ)-1) := by linarith
  have hc' := zero_le_one.trans hc
  have hx := hm.quasiMeasurePreserving.ae (line_cost_one hd hp)
  have hy := hm'.quasiMeasurePreserving.ae (line_cost_one hd hp')
  have hH : 1 ≤ a⁻¹^(d-1) := one_le_pow₀ ((one_le_inv₀ ha.1).mpr ha.2)
  rw [abs_of_nonpos (Real.log_nonpos ha.1.le ha.2),← Real.log_inv,← Real.log_pow]
  refine Dyadic.pair_estimate ((cost_measurable P).comp measurable_fst)
    ((cost_measurable P').comp measurable_snd) hx hy (sq_nonneg _) hH ?_ ?_ ?_
  · intro u hu
    have hs := measurableSet_le (measurable_const (a := u)) (cost_measurable P)
    refine (hm.measureReal_preimage hs.nullMeasurableSet).trans_le ?_
    exact (line_cost_tail hd hp (zero_lt_one.trans_le hu)).trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ hc (by decide : 2 ≠ 0)) (sq_nonneg _))
  · intro u hu
    have hs := measurableSet_le (measurable_const (a := u)) (cost_measurable P')
    refine (hm'.measureReal_preimage hs.nullMeasurableSet).trans_le ?_
    exact (line_cost_tail hd hp' (zero_lt_one.trans_le hu)).trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ hc (by decide : 2 ≠ 0)) (sq_nonneg _))
  · intro u v hu hv
    refine (pairLaw_bound_real d ha {Q | u ≤ cost (overlap Q P)}
      {Q | v ≤ cost (overlap Q P')}).trans ?_
    have h₁ := line_cost_tail hd hp (zero_lt_one.trans_le hu)
    have h₂ := line_cost_tail hd hp' (zero_lt_one.trans_le hv)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ measureReal_nonneg
      (by positivity)) (zero_le_one.trans hH)).trans_eq (by ring)

end Kpz.Profile.PhaseWord
