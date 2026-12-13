import Kpz.Profile.WaveModel
import Kpz.Profile.WaveComposition

/-!
# Identifying the conditional law of the physical frequency

In a representation where the time evolution multiplies by a pure
phase, the conditional law of its generator is determined by the
matrix elements in the momentum fibres. A countable set of times
suffices, since characteristic functions are continuous.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


/-- The same spectral coordinates represent all translations in time. -/
structure JointRows.Physical (J : JointRows hS q Q κ) : Prop where
  time : ∀ t : ℝ, Diagonal J.spectrum (U t)
    (fun p => Complex.exp ((t : ℂ) * J.ω p * Complex.I))
  surjective : Function.Surjective J.spectrum.transform

theorem time_marginal [IsMarkovKernel κ] (htr : trace q = 0)
    (hn : ev q = qv Q 0) {D : ChargeSpectrum Q κ} {ω : ℝ × Ω → ℝ}
    (hm : Measurable ω)
    (ha : ∀ t : ℝ, Diagonal D (U t)
      (fun p => Complex.exp ((t : ℂ) * ω p * Complex.I))) :
    ∀ᵐ k ∂brillouin, (κ k).map (fun z => ω (k,z)) = Sk q k := by
  have he (t : ℝ) : ∀ᵐ k ∂brillouin,
      charFun ((κ k).map (fun z => ω (k,z))) t = charFun (Sk q k) t := by
    have h := (ha t).conditional (by fun_prop) (by intro p; simp [Complex.norm_exp])
      ((swapBond d).fibred_U t) (a := chargeFibre q htr) hn
    filter_upwards [h] with k hk
    have hω : Measurable (fun z => ω (k,z)) := by fun_prop
    rw [charFun_apply_real,integral_map hω.aemeasurable (by fun_prop),
      (swapBond d).charFun_Sk htr,← (swapBond d).inner_ek_Uf htr,ek,chargeFibre_eq htr]
    exact hk
  filter_upwards [ae_all_iff.mpr (fun t : ℚ => he t)] with k hk
  exact Measure.ext_of_charFun
    (Rat.denseRange_cast.equalizer continuous_charFun continuous_charFun (funext hk))

end Kpz.Profile.Cut
