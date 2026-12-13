module

public import Squeezing.GraphEnergyVolumeTrial

@[expose] public section

/-!
# The graph energy is independent of the planar direction

Distinct-site moments in the tilted product determine each component
of the interaction since the graph is hollow. Regularity then reduces
the score to the scalar entropy and polarization.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Volume
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace
open Finset

open Exchange ThermalQuench GraphDynamics GibbsSymmetry
variable {N : ℕ} {x y p β J Jz : ℝ} {A : Single} {i j : Fin N}
variable {P : Mat N}
variable {r : ℝ} {b : OrthonormalBasis (Config N) ℂ (Space N)}


variable {c : ℝ}

theorem Tilted.component (hb : Tilted b x y) (h : Regular P c) (hp : |p| < 1)
    (ha : Projection x y A r) :
    mean (trial b p) (GraphEnergy.component A P) = N*(r*p)^2/4 := by
  have he (i j) : mean (trial b p) ((P i j:ℂ) • (site A i * site A j)) =
      P i j * ((r*p)^2/4) := by
    rw [mean_scale,site,site,scalar_mul,mul_scalar,
      show (1/2:ℂ)=((1/2:ℝ):ℂ) by push_cast; rfl,mean_scale,mean_scale]
    by_cases he : i=j
    · subst j
      rw [h.hollow,zero_mul,zero_mul]
    rw [hb.pair hp ha he]
    ring
  simp only [GraphEnergy.component,mean_sum,he,←sum_mul,h.rows,one_mul,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem Tilted.energy (hb : Tilted b x y) (h : Regular P c) (hp : |p| < 1)
    (hu : x^2+y^2 = 1) (J Jz : ℝ) :
    mean (trial b p) (xxz 0 J Jz P) = -(N:ℝ)*J*p^2/8 := by
  rw [xxz,mean_sub,mean_zero,mean_scale,V,mean_add,mean_add,
    component_scale,component_scale,component_scale,mean_scale,mean_scale,mean_scale,
    hb.component h hp (projection_x _ _),hb.component h hp (projection_y _ _),
    hb.component h hp (projection_z _ _)]
  linear_combination -(N:ℝ)*J*p^2/8 * hu

theorem Tilted.pressure (hb : Tilted b x y) (h : Regular P c) (hp : |p| < 1)
    (hu : x^2+y^2 = 1) (J Jz β : ℝ)
    (e : OrthonormalBasis (Config N) ℂ (Space N)) (E : Config N → ℝ) :
    N*spinEntropy p + N*(β*J/2)*p^2/4 - (∑ i, expval (trial b p) (e i)*E i) -
      Real.log (weight (fun i => expval (base (xxz 0 J Jz P) β) (e i)) E) ≤
        ProductEnergy.logZ (xxz 0 J Jz P) β := by
  have hh := pressure_test (trialFrame b hp) (ferro_symm J Jz P) e E β
  rw [trial_entropy b hp,hb.energy h hp hu] at hh
  linarith only [hh]

end Squeezing.GraphEnergy.Volume
