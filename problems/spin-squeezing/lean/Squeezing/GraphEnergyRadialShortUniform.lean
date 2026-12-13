module

public import Squeezing.GraphEnergyRadialShortLimits

@[expose] public section

/-!
# A lower bound on the uniform magnet from a hollow comparison matrix
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open MeanField Sharp
open WeightedTorque (bound_single bounds_pair prefactor logZ_bounds mismatch_thermal)
open HybridGibbs Mixed MixedNoise Velocity.Pointer ProductEnergy GraphDynamics
open Layer.Thermal (pressure Ordered)
variable {P : Mat N} {A : Single} {u v c m J Jz β t : ℝ}

open RotationSpectrum (Magnet)
open Gaussian (system tailCost)

open Gaussian (charge step level)
open GraphSpin (P_hermitian P_idem P_commute P_sum P_level P_casimir)

open Gaussian (step_pos)
variable {C K τ W R : ℝ}

def hollowMean (N : ℕ) : Mat N :=
  uniform N - ((N:ℝ)-1)⁻¹ • (1-uniform N)

theorem hollow_regular (hn : 2 ≤ N) : Regular (hollowMean N) 0 := by
  have hn' : 0 < N := by omega
  have hN : (1:ℝ) < N := by exact_mod_cast show 1 < N by omega
  have h₁ : (0:ℝ) < N-1 := sub_pos.mpr hN
  refine ⟨(uniform_symm N).sub ((Matrix.isSymm_one.sub (uniform_symm N)).smul _),?_,?_,?_⟩
  · intro i
    simp only [hollowMean,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
      Finset.sum_sub_distrib,←Finset.mul_sum,uniform_rows hn',Matrix.one_apply]
    simp
  · intro i
    rw [hollowMean,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,
      Matrix.one_apply_eq,uniform_apply]
    field_simp
    ring
  · intro i j hij
    rw [hollowMean,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,
      Matrix.one_apply_ne hij,uniform_apply,zero_div,zero_sub,mul_neg,sub_neg_eq_add]
    positivity

theorem hollow_domination (hn : 2 ≤ N) : (uniform N - hollowMean N).PosSemidef := by
  have hN : (1:ℝ) < N := by exact_mod_cast show 1 < N by omega
  rw [hollowMean,sub_sub_cancel]
  exact (transverse_psd (by omega : 0 < N)).smul (inv_nonneg.mpr (sub_nonneg.mpr hN.le))

theorem component_mono {T : Mat N} (hp : (T-P).PosSemidef) (ha : Axis A) (w : Space N) :
    expval (component A P) w ≤ expval (component A T) w := by
  have hh := component_nonneg ha hp w
  rwa [sub_eq_add_neg T,component_add,component_neg,←sub_eq_add_neg,eval_sub,sub_nonneg] at hh

theorem pressure_mono {T : Mat N} (hp : (T-P).PosSemidef)
    (hJ : 0 ≤ J) (hz : 0 ≤ Jz) (hβ : 0 ≤ β) :
    ProductEnergy.logZ (xxz 0 J Jz P) β ≤ ProductEnergy.logZ (xxz 0 J Jz T) β := by
  let f := (system J Jz P).frame
  let d := Thermal.gibbs_density (ferro_symm J Jz P) β
  have hm : mean (base (xxz 0 J Jz P) β) (coupling P (β*J/2) (β*Jz/2)) ≤
      mean (base (xxz 0 J Jz P) β) (coupling T (β*J/2) (β*Jz/2)) := by
    rw [base_mean (ferro_symm _ _ _),base_mean (ferro_symm _ _ _),
      show xxz 0 J Jz P = (system J Jz P).H from rfl,f.weighted,f.weighted]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (f.prob_pos _ _).le
    simp only [generator,plane,form_add,expval_rsmul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add (component_mono hp x_axis _)
        (component_mono hp y_axis _)) (by positivity))
      (mul_le_mul_of_nonneg_left (component_mono hp z_axis _) (by positivity))
  obtain ⟨b,E,he⟩ := eigenbasis _ (ferro_symm J Jz T)
  let : NeZero (2^N) := ⟨by positivity⟩
  rw [pressure_id,ProductEnergy.logZ_eq he]
  refine (add_le_add_right hm _).trans ?_
  rw [MeanField.score_eq,mean_scale]
  linarith only [d.variational he β]

theorem uniform_lower (hn : 2 ≤ N) (hJ : 0 ≤ J) (hz : 0 ≤ Jz) (hβ : 0 ≤ β) :
    N*Real.log 2 + Real.log (Volume.width N (β*J/2)) - Volume.lowerCost ≤
      ProductEnergy.logZ (xxz 0 J Jz (uniform N)) β :=
  (Volume.lower (hollow_regular hn) hn J Jz β).trans
    (pressure_mono (hollow_domination hn) hJ hz hβ)


end Squeezing.GraphEnergy.Radial
