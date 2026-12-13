module

public import Squeezing.GraphEnergyGaussianSeedBalanced
public import Squeezing.GraphEnergyGaussianSeedUnbiased

@[expose] public section

/-!
# Allowing the inverse temperature to depend on volume

Multiplying the Hamiltonian by the ratio of the actual and limiting
inverse temperatures keeps the Gibbs state unchanged at the limiting
temperature. The same ratio rescales the physical time.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology



section Finite
variable {N k : ℕ} {H Q : Op N} {v b β K : ℝ}

def rescale (H : Op N) (v : ℝ) := (v:ℂ) • H

theorem rescale_symm (h : H.toLinearMap.IsSymmetric) (v : ℝ) :
    (rescale H v).toLinearMap.IsSymmetric :=
  LinearMap.IsSymmetric.smul (Complex.conj_ofReal v) h

theorem rescale_commute (h : Commute H Q) (v : ℝ) : Commute (rescale H v) Q :=
  HybridQuench.commute_scalar h _

theorem rescale_propagator (H : Op N) (v t : ℝ) :
    propagator (rescale H v) t = propagator H (v*t) := by
  rw [propagator,rescale,smul_smul,propagator,Complex.ofReal_mul]
  congr 2
  ring

theorem rescale_root (H : Op N) (hβ : 0 < β) (b : ℝ) :
    gibbsRoot (rescale H (b/β)) β = gibbsRoot H b := by
  have hb : (β:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  rw [gibbsRoot,rescale,smul_smul,smul_smul,gibbsRoot,
    show -(β:ℂ)*((b/β:ℝ):ℂ) = -(b:ℂ) by rw [Complex.ofReal_div];field_simp,
    show ((-β/2:ℝ):ℂ)*((b/β:ℝ):ℂ) = ((-b/2:ℝ):ℂ) by
      rw [←Complex.ofReal_mul];congr 1;field_simp]

theorem rescale_gibbs (h : H.toLinearMap.IsSymmetric) (hβ : 0 < β) (b : ℝ) (A : Op N) :
    gibbs (rescale H (b/β)) A β = gibbs H A b := by
  rw [←base_mean (rescale_symm h _),←base_mean h,base,rescale_root _ hβ]
  rfl

theorem rescale_bound (h : Expansion H k K (K*N)) (hK : 0 ≤ K) (hv : |v| ≤ 2) :
    Expansion (rescale H v) k (2*K) (2*K*N) := by
  have hh := h.smul (v:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,←mul_assoc] at hh
  exact hh.grow le_rfl (mul_le_mul_of_nonneg_right hv hK)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv hK) (Nat.cast_nonneg _))

theorem rescale_sample (H : Op N) (hn : 0 < N) (hβ : 0 < β) (b : ℝ) :
    Seed.spinSample (rescale H (b/β)) hn β = Seed.spinSample H hn b ∧
      Velocity.Pointer.sample (rescale H (b/β)) hn β = Velocity.Pointer.sample H hn b := by
  constructor
  · rw [Seed.spinSample,Seed.sample,rescale_root _ hβ]
    rfl
  rw [Velocity.Pointer.sample,Velocity.Pointer.state,ensemble,base,rescale_root _ hβ]
  rfl

end Finite


end Squeezing.GraphEnergy.Gaussian
