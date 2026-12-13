module

public import Squeezing.ProductEnergyAction

@[expose] public section

/-!
# From an angularly averaged preparation to the laboratory torque

Only charge-neutral observables are needed to control the norm of
a single charged torque. Any preparation that agrees on these
observables can therefore be used in the comparison of logarithms.
The uniform angular average is one such choice.
-/

noncomputable section
namespace Squeezing.ProductEnergy

open ChainOperators Conjecture GuardHilbert TowerIdentity Mixed MixedNoise Ward Velocity
open GibbsSymmetry MeasureTheory

variable {N : ℕ} {σ η A H T Q L : Op N} {β l M C r W : ℝ}

def Agree (Q σ η : Op N) := ∀ B, Commute Q B → mean σ B = mean η B

def twirl (Q σ : Op N) : Op N :=
  ((2*Real.pi)⁻¹:ℝ) • ∫ t in (0:ℝ)..2*Real.pi, evolve (propagator Q t) σ

theorem propagator_continuous (Q : Op N) : Continuous (propagator Q) := by
  rw [continuous_iff_continuousAt]
  intro t
  simpa only [sub_zero] using (phase_derivative Q t 0).continuousAt

theorem evolution_continuous (Q σ : Op N) : Continuous (fun t => evolve (propagator Q t) σ) :=
  ((propagator_continuous Q).mul continuous_const).mul
    (ContinuousLinearMap.adjoint.continuous.comp (propagator_continuous Q))

theorem mean_dual (Q σ B : Op N) (t : ℝ) :
    mean (evolve (propagator Q t) σ) B = mean σ (translate Q B t) := by
  rw [mean,mean,evolve,translate,mul_assoc,mul_assoc,cyclic]
  simp only [mul_assoc]

theorem agree_twirl (hQ : Q.toLinearMap.IsSymmetric) (σ : Op N) :
    Agree Q σ (twirl Q σ) := by
  intro B hc
  have hp : 0 < 2*Real.pi := by positivity
  let f := fun t => evolve (propagator Q t) σ
  have hi : IntegrableOn f (Set.Ioc 0 (2*Real.pi)) :=
    (evolution_continuous Q σ).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hv (t) : readout B (f t) = mean σ B := by
    change mean (evolve (propagator Q t) σ) B = _
    rw [mean_dual,translate_unchanged hQ hc]
  change mean σ B = readout B (((2*Real.pi)⁻¹:ℝ) • ∫ t in (0:ℝ)..2*Real.pi, f t)
  rw [map_smul,intervalIntegral.integral_of_le hp.le,←(readout B).integral_comp_comm hi]
  simp only [hv]
  rw [←intervalIntegral.integral_of_le hp.le,intervalIntegral.integral_const,sub_zero,
    smul_eq_mul,smul_eq_mul,inv_mul_cancel_left₀ hp.ne']

theorem Agree.rms_equal (h : Agree Q σ η) (hc : Commute Q (star L*L)) :
    ProductEnergy.rms σ L = ProductEnergy.rms η L := by
  unfold ProductEnergy.rms Ward.prepared
  rw [h _ hc]

theorem Agree.translated (h : Agree Q σ η) (hH : H.toLinearMap.IsSymmetric)
    (hc : Commute H Q) (hl : Commute Q (star L*L)) (t : ℝ) :
    rms σ (translate H L t) = rms (evolve (propagator H t) η) L := by
  rw [←rms_translate hH]
  apply h.rms_equal
  rw [←translate_star,←translate_mul hH]
  exact translate_preserves hH hc hl t

def torqueBound (β l M C r W : ℝ) :=
  trajectoryBound β (middle β l) l M C / (r/2) + offset r (r/2) W

theorem Frame.torque (a : Frame η A) (h : Agree Q σ η) (hH : H.toLinearMap.IsSymmetric)
    (hT : T.toLinearMap.IsSymmetric) (hc : Commute (H+T) Q) (hL : Commute Q (star L*L))
    (hβ : 0 ≤ β) (hl : β < l) (hm : Exponential (Pointer.base H β) T l M)
    (h₀ : D₂ η A (gibbsLog H β) ≤ C) (hr : 0 < r)
    (hw : Exponential (Pointer.base H β) L r W) (t : ℝ) :
    rms σ (translate (H+T) L t) ≤ torqueBound β l M C r W := by
  have hg : (H+T).toLinearMap.IsSymmetric := hH.add hT
  have hp := a.transport (propagator_unitary hg t)
  rw [h.translated hg hc hL]
  apply (hp.moment (gibbsFrame hH β) (half_pos hr) (half_lt_self hr) hw).trans
  exact add_le_add_left (div_le_div_of_nonneg_right
    (a.trajectory hH hT hβ hl hm h₀ t) (half_pos hr).le) _

end Squeezing.ProductEnergy
