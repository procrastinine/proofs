module

public import Squeezing.WeightedGraph

@[expose] public section

/-!
# Equilibrium torque at positive temperature
-/

noncomputable section
namespace Squeezing.WeightedTorque
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
variable {N : ℕ} {σ L R A B G T : Op N} {x s t b z C K : ℝ}

open Layer.Thermal GraphDynamics
open GraphEnergy.Sharp (strength limit rate)
variable {P : Mat N} {J Jz β c m M : ℝ}

theorem logZ_bounds (h : Regular P 0) (hg : Gap P c) (hc : 0 < c)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β) (hm : Phase (β*J/2) m) (hn : 0 < N) :
    let q := N*pressure (β*J/2) m
    let l := logZ (xxz 0 J Jz P) β
    q ≤ l ∧ l ≤ q + limit J Jz β c * rate P := by
  refine ⟨pressure_lower h hm Jz,?_⟩
  have hh := Sharp.capped h hg hc hz hj hβ hm hn _ (gibbs_density (ferro_symm J Jz P) β)
  rw [←score_eq,←pressure_id] at hh
  exact hh

theorem mismatch_thermal (h : G.toLinearMap.IsSymmetric) (β q : ℝ) :
    rms (base G β) (mismatch (gibbsLog G β) (((-β:ℝ):ℂ) • G) q) =
      |q-logZ G β| := by
  have he : mismatch (gibbsLog G β) (((-β:ℝ):ℂ) • G) q =
      ((q-logZ G β:ℝ):ℂ) • (1:Op N) := by
    rw [mismatch,gibbsLog,Complex.ofReal_neg,Complex.ofReal_sub,
      sub_smul (q:ℂ) (logZ G β:ℂ) (1:Op N)]
    abel
  have d := gibbsFrame h β
  rw [he,ProductEnergy.rms,prepared_smul d.positive,prepared_one d.trace,mul_one,
    Complex.norm_real,Real.norm_eq_abs]

theorem thermal (h : Regular P 0) (hg : Gap P c) (hc : 0 < c)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β) (hm : Phase (β*J/2) m) (hn : 0 < N) :
    let B := xxz 0 J Jz (P-uniform N)
    let ρ := base (xxz 0 J Jz P) β
    let bound := prefactor J Jz β c (limit J Jz β c) * rate P
    rms ρ (torque B (jx N)) ≤ bound ∧ rms ρ (torque B (jy N)) ≤ bound := by
  have hh := logZ_bounds h hg hc hz hj hβ hm hn
  refine graph_bound h hg hc hz hj hβ hm hn (gibbsFrame (ferro_symm _ _ _) _)
    (Sharp.limit_pos _ _ hm.positive).le ?_
  rw [mismatch_thermal (ferro_symm _ _ _),abs_of_nonpos (sub_nonpos.mpr hh.1)]
  linarith only [hh.2]

end Squeezing.WeightedTorque
