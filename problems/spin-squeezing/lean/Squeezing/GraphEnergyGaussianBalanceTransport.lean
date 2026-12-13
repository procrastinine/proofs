module

public import Squeezing.GraphEnergyGaussianBalanceRoot

@[expose] public section

/-!
# A finite Gibbs transport inequality

For any charge-one observable the only errors are the two thermal norms
of its commutator with the part of the Hamiltonian left after subtraction
of a quadratic charge term. A uniform charge bound makes the coefficient
independent of volume.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open GibbsSymmetry RotationSpectrum.Radius

variable {N : ℕ} {w : Magnet N} {β a D : ℝ}


theorem transport_bound (f : w.Frame) (hβ : 0 ≤ β) (hD : 0 ≤ D)
    (hd : ∀ i, shift N a (f.charge i) ≤ D) :
    hs (error w β a) ≤ price β D *
      (thermal w.H (remainder w a) β + thermal w.H (star (remainder w a)) β) := by
  have hp : 0 ≤ price β D := by unfold price; positivity
  apply (sq_le_sq₀ hs_nonneg (mul_nonneg hp (add_nonneg thermal_nonneg thermal_nonneg))).mp
  apply (error_bound f hβ hD hd).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [Magnet.width,gibbs_add,add_sq,thermal_sq w.hH,thermal_sq w.hH,star_star]
  exact add_le_add_left (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by norm_num) thermal_nonneg) thermal_nonneg)) _

theorem charge_bound (f : w.Frame) (hQ : ‖w.Q‖ ≤ (N:ℝ)/2) (i : f.ι) :
    |f.charge i| ≤ (N:ℝ)/2 := by
  rw [←level_expval _ _ _ (f.B.norm_eq_one i) (f.hq i)]
  exact (abs_expval_le _ _ (f.B.norm_eq_one i)).trans hQ

theorem shift_bound {q : ℝ} (hn : 0 < N) (hq : |q| ≤ (N:ℝ)/2) (a : ℝ) :
    |shift N a q| ≤ |a| := by
  have h₁ : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  rw [shift_eq,abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  have hi := (abs_add_le q (1/2)).trans
    (add_le_add hq (le_of_eq (abs_of_pos (by norm_num : (0:ℝ)<1/2))))
  apply (mul_le_mul_of_nonneg_left (hi.trans (by linarith : (N:ℝ)/2+1/2 ≤ N))
    (by positivity : 0 ≤ |a|/N)).trans_eq
  exact div_mul_cancel₀ _ (by positivity)

theorem transport (hn : 0 < N) (hβ : 0 ≤ β) (hQ : ‖w.Q‖ ≤ (N:ℝ)/2) {K : Op N}
    (h : w.H = ((a/(2*N):ℝ):ℂ) • (w.Q*w.Q) + K) :
    hs (w.A * gibbsRoot w.H β - gibbsRoot w.H β * w.A * tilt w β a) ≤
      price β |a| * (thermal w.H (K*w.A-w.A*K) β + thermal w.H (star (K*w.A-w.A*K)) β) := by
  rw [←commutator_of_split h]
  exact transport_bound w.frame hβ (abs_nonneg _) fun i =>
    (le_abs_self _).trans (shift_bound hn (charge_bound w.frame hQ i) _)


end Squeezing.GraphEnergy.Gaussian.Balance
