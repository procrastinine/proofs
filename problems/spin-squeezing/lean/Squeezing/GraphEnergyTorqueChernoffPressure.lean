module

public import Squeezing.GraphEnergyTorqueChernoff
public import Squeezing.GraphEnergyMeanPrediction

@[expose] public section

/-!
# From a pressure comparison to a measurement bound

A pressure cap for the affine perturbation by the measured operator
controls its moment generating function. The price for noncommutation
is quadratic in the perturbation and linear in inverse temperature.
Any additive error in the pressure estimate passes through unchanged.
-/

noncomputable section
namespace Squeezing.GraphEnergy.TorqueChernoff
open ChainOperators GuardHilbert HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity Velocity.Pointer Ward GibbsSymmetry
  TowerIdentity QuarticThermal.Distance
open ProductEnergy (logZ logZ_eq)
open DiagonalPressure (deformed deformed_symm)
open scoped InnerProductSpace
open Finset

variable {N k l : ℕ} {H G X D : Op N} {β x R K L J B M c q : ℝ}


theorem capped_iff_log (h : G.toLinearMap.IsSymmetric) :
    Capped G c ↔ logZ G (-1) ≤ c := by
  obtain ⟨b,E,he⟩ := eigenbasis G h
  let : NeZero (2^N) := ⟨by positivity⟩
  rw [capped_iff h he,logZ_eq he,Real.log_le_iff_le_exp (partition_pos _ _)]

theorem cap_stable (h : Capped G c) (he : ‖H-G‖ ≤ q) : Capped H (c+q) := by
  intro σ d
  have hu := (le_abs_self _).trans ((mean_norm d (H-G)).trans he)
  rw [mean_sub] at hu
  linarith only [h σ d,hu]

theorem exp_trace (h : H.toLinearMap.IsSymmetric) (β : ℝ) :
    (basisTrace (NormedSpace.exp ((-β:ℂ) • H))).re = Real.exp (logZ H β) := by
  obtain ⟨b,E,he⟩ := eigenbasis H h
  let : NeZero (2^N) := ⟨by positivity⟩
  rw [gibbs_partition he,Complex.ofReal_re,logZ_eq he,Real.exp_log (partition_pos _ _)]

theorem product_trace (h : H.toLinearMap.IsSymmetric) (D : Op N) (β x : ℝ) :
    mean (NormedSpace.exp ((-β:ℂ) • H)) (expo D (x:ℂ)) =
      mgf H D β x * Real.exp (logZ H β) := by
  obtain ⟨b,E,he⟩ := eigenbasis H h
  let : NeZero (2^N) := ⟨by positivity⟩
  rw [mgf,gibbs,gibbs_partition he,Complex.div_ofReal_re,logZ_eq he,
    Real.exp_log (partition_pos _ _),div_mul_cancel₀ _ (partition_pos _ _).ne']
  rfl

theorem affine_trace (h : H.toLinearMap.IsSymmetric) (hd : D.toLinearMap.IsSymmetric)
    (w : Nested D H R L) (hr : 0 < R) (hl : 0 ≤ L) (hx : L*|x| ≤ R)
    (hp : Capped ((q:ℂ) • H + (x:ℂ) • D) c) :
    mean (expo H (q:ℂ)) (expo D (x:ℂ)) ≤ Real.exp (c + |q| * (L^2*x^2/2)) := by
  have ha := scalar_symmetric h q
  have hb := scalar_symmetric hd x
  have hs := deformed_symm ha hb
  have he := (capped_iff_log hs).mp (cap_stable hp (deformation w hr hl hx q))
  apply (DiagonalPressure.reverse ha hb).trans
  have ht := exp_trace hs (-1)
  rw [DiagonalPressure.unit] at ht
  exact ht.trans_le (Real.exp_le_exp.mpr he)

theorem pressure_transfer (h : H.toLinearMap.IsSymmetric) (hd : D.toLinearMap.IsSymmetric)
    (w : Nested D H R L) (hr : 0 < R) (hl : 0 ≤ L) (hx : L*|x| ≤ R)
    (hp : Capped ((-β:ℂ) • H + (x:ℂ) • D) (logZ H β+c)) :
    mgf H D β x ≤ Real.exp (c + |β| * (L^2*x^2/2)) := by
  have hu := affine_trace h hd w hr hl hx (q:=-β) (c:=logZ H β+c)
    (by rw [Complex.ofReal_neg]; exact hp)
  rw [expo,Complex.ofReal_neg,product_trace h,abs_neg] at hu
  apply le_of_mul_le_mul_right _ (Real.exp_pos (logZ H β))
  exact hu.trans_eq (by rw [←Real.exp_add]; congr 1; ring)

theorem log_transfer (h : H.toLinearMap.IsSymmetric) (hd : D.toLinearMap.IsSymmetric)
    (w : Nested D H R L) (hr : 0 < R) (hl : 0 ≤ L) (hx : L*|x| ≤ R)
    (hp : logZ ((-β:ℂ) • H + (x:ℂ) • D) (-1) ≤ logZ H β+c) :
    Real.log (mean (NormedSpace.exp ((-β:ℂ) • H)) (expo D (x:ℂ))) ≤
      logZ H β+c + |β| * (L^2*x^2/2) := by
  obtain ⟨b,E,he⟩ := eigenbasis H h
  have hs : (((-β:ℂ) • H + (x:ℂ) • D).toLinearMap).IsSymmetric := by
    rw [←Complex.ofReal_neg]
    exact (scalar_symmetric h (-β)).add (scalar_symmetric hd x)
  have hu := pressure_transfer h hd w hr hl hx ((capped_iff_log hs).mpr hp)
  rw [product_trace h,Real.log_mul (mgf_pos he hd β x).ne' (Real.exp_pos _).ne',Real.log_exp]
  linarith only [(Real.log_le_iff_le_exp (mgf_pos he hd β x)).mpr hu]


end Squeezing.GraphEnergy.TorqueChernoff
