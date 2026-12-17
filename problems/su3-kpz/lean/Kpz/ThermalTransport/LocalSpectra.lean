import Kpz.ThermalTransport.Ward

/-!
# Spectral mass of a local observable

A frequency window defines a nonnegative quadratic form on the local
vectors. In particular an exact time derivative contributes at most
the squared radius times the static mass of its primitive.
-/

noncomputable section

open MeasureTheory Set Kpz.Setting
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.ThermalTransport.Equilibrium

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Equilibrium H) {a b v w : H}

theorem measure_smul (ha : a ∈ E.core) (z : ℂ) (k : ℝ) :
    E.μ (z • a) k = ENNReal.ofReal (‖z‖^2) • E.μ a k := by
  have : IsFiniteMeasure (ENNReal.ofReal (‖z‖^2) • E.μ a k) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [E.transform (E.core.smul_mem z ha),Fibre.charFun_smul',E.transform ha,
    ENNReal.toReal_ofReal (sq_nonneg _),phi,phi,← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [map_smul,map_smul,inner_smul_left,inner_smul_right,
    ← mul_assoc (conj z),Complex.conj_mul',Complex.ofReal_pow]
  ring

theorem measure_parallelogram (ha : a ∈ E.core) (hb : b ∈ E.core) (k : ℝ) :
    E.μ (a+b) k + E.μ (a-b) k = (E.μ a k + E.μ b k) + (E.μ a k + E.μ b k) := by
  have hp := E.core.add_mem ha hb
  have hm := E.core.sub_mem ha hb
  refine Measure.ext_of_charFun (funext fun t => ?_)
  simp only [Fibre.charFun_add_measure,E.transform ha,E.transform hb,E.transform hp,E.transform hm,phi]
  have hs := (E.summable_phi ha ha k t).add (E.summable_phi hb hb k t)
  rw [← (E.summable_phi hp hp k t).tsum_add (E.summable_phi hm hm k t),
      ← (E.summable_phi ha ha k t).tsum_add (E.summable_phi hb hb k t)]
  rw [← hs.tsum_add hs]
  refine tsum_congr fun i => ?_
  simp only [map_add,map_sub,inner_add_left,inner_add_right,
    inner_sub_left,inner_sub_right]
  ring

def band (a : H) (k r : ℝ) := (E.μ a k).real (Icc (-r) r)

theorem band_nonneg (a : H) (k r : ℝ) : 0 ≤ E.band a k r := measureReal_nonneg

theorem band_smul (ha : a ∈ E.core) (z : ℂ) (k r : ℝ) :
    E.band (z • a) k r = ‖z‖^2 * E.band a k r := by
  rw [band,band,E.measure_smul ha,measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal (sq_nonneg _)]

theorem band_add (ha : a ∈ E.core) (hb : b ∈ E.core) (k r : ℝ) :
    E.band (a+b) k r ≤ 2*(E.band a k r + E.band b k r) := by
  have h := congrArg (fun μ : Measure ℝ => μ.real (Icc (-r) r)) (E.measure_parallelogram ha hb k)
  rw [measureReal_add_apply,measureReal_add_apply,measureReal_add_apply] at h
  rw [two_mul]
  exact (le_add_of_nonneg_right (E.band_nonneg (a-b) k r)).trans_eq h

theorem band_sub (ha : a ∈ E.core) (hb : b ∈ E.core) (k r : ℝ) :
    E.band (a-b) k r ≤ 2*(E.band a k r + E.band b k r) := by
  have h := E.band_add ha (E.core.smul_mem (-1:ℂ) hb) k r
  rw [E.band_smul hb,norm_neg,norm_one,one_pow,one_mul,neg_one_smul,← sub_eq_add_neg] at h
  exact h

theorem band_derivative (hv : v ∈ E.core) (hw : w ∈ E.core)
    (hd : ∀ t, HasDerivAt (fun s => E.U s v) (E.U t w) t) (k r : ℝ) :
    E.band w k r ≤ r^2 * (E.μ v k).real univ := by
  have h : E.μ w k (Icc (-r) r) ≤ ENNReal.ofReal (r^2) * E.μ v k univ := by
    rw [← E.spectral_derivative hv hw hd,withDensity_apply _ measurableSet_Icc]
    calc
      _ ≤ ∫⁻ _ in Icc (-r) r, ENNReal.ofReal (r^2) ∂E.μ v k := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem (μ:=E.μ v k) measurableSet_Icc] with x hx
        exact ENNReal.ofReal_le_ofReal (by nlinarith [hx.1,hx.2])
      _ ≤ _ := by
        rw [lintegral_const,Measure.restrict_apply_univ]
        exact mul_le_mul_right (measure_mono (subset_univ _)) _
  simpa only [band,Measure.real,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)] using
    ENNReal.toReal_mono (by finiteness) h

end Kpz.ThermalTransport.Equilibrium
