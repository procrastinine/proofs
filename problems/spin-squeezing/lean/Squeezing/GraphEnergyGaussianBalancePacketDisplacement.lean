module

public import Squeezing.GraphEnergyGaussianBalancePacketFlow
public import Squeezing.GraphEnergyGaussianBalanceTransport

@[expose] public section

/-!
# Time dependence of the packet error

Subtracting the quadratic phase before estimating the error leaves
only the thermal commutator of the remaining Hamiltonian. The proof
uses the Lipschitz bound for a scalar phase in a joint energy and
charge basis.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open GibbsSymmetry RotationSpectrum.Radius
open Finset
open GraphSpin (P P_commute P_idem P_hermitian P_mul casimir_P spin)
namespace Packet

variable {N j k l : ℕ}

variable {T A X Y B : Op N} {w : Magnet N} {β a z : ℝ}

open ChargeWave (phase_add norm_phase phase_lipschitz)
variable {f : w.Frame} {t : ℝ}


theorem comm_entry (f : w.Frame) (T : Op N) (g : f.ι → ℂ)
    (h : ∀ i, T (f.B i) = g i • f.B i) (β : ℝ) (i j : f.ι) :
    ⟪f.B j, ((T*w.A-w.A*T)*gibbsRoot w.H β) (f.B i)⟫_ℂ =
      (g j-g i) * ((Real.sqrt (f.prob β i):ℂ) * f.entry w.A i j) := by
  rw [mul_apply_eq_comp,root_diagonal f,map_smul,inner_smul_right,sub_apply,
    inner_sub_right,mul_apply_eq_comp,mul_apply_eq_comp,h,map_smul,inner_smul_right,
    diagonal_move f T g h,Magnet.Frame.entry]
  ring

theorem motion_hs (w : Magnet N) (a t : ℝ) (T : Op N) :
    hs (motion w a t*T) = hs T := by
  let f := w.frame
  apply (sq_eq_sq₀ hs_nonneg hs_nonneg).mp
  rw [hs_entries f.B,hs_entries f.B]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_apply_eq_comp,diagonal_move f _ _ (motion_diagonal f a t),norm_mul,
    norm_phase,one_mul]

theorem motion_change (w : Magnet N) (β a t : ℝ) :
    hs ((motion w a t*w.A-w.A*motion w a t)*gibbsRoot w.H β) ≤
      |t| * thermal w.H (Balance.remainder w a) β := by
  let f := w.frame
  apply (sq_le_sq₀ hs_nonneg (mul_nonneg (abs_nonneg _) thermal_nonneg)).mp
  rw [thermal_root w.hH,←commutator,mul_pow,hs_entries f.B,hs_entries f.B,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [comm_entry f _ _ (motion_diagonal f a t),comm_entry f _ _ (free_diagonal f a),
    ←mul_pow,norm_mul,←Complex.ofReal_sub]
  conv_rhs => rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,←mul_assoc |t|]
  have hu := phase_lipschitz (-t*free f a j) (-t*free f a i)
  rw [←mul_sub,abs_mul,abs_neg] at hu
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hu (norm_nonneg _)) 2

theorem motion_defect (w : Magnet N) (β a t : ℝ) :
    hs (defect w β a (amplitude w β a t)) ≤
      hs (error w β a) + |t| * thermal w.H (Balance.remainder w a) β := by
  have he : defect w β a (amplitude w β a t) =
      motion w a t*error w β a -
        (motion w a t*w.A-w.A*motion w a t)*gibbsRoot w.H β := by
    simp only [defect,amplitude,error,mul_sub,sub_mul,mul_assoc]
    abel
  rw [he]
  exact hs_sub.trans (add_le_add (motion_hs _ _ _ _).le (motion_change _ _ _ _))

theorem motion_energy (w : Magnet N) (β a t : ℝ) :
    energy w β a (amplitude w β a t) ≤
      2*(hs (error w β a) + |t| * thermal w.H (Balance.remainder w a) β)^2 := by
  rw [energy,amplitude_star,two_mul]
  have he := motion_defect w β a (-t)
  rw [abs_neg] at he
  exact add_le_add (pow_le_pow_left₀ hs_nonneg (motion_defect _ _ _ _) 2)
    (pow_le_pow_left₀ hs_nonneg he 2)

theorem dynamic_transport (hn : 0 < N) (hβ : 0 ≤ β) (hQ : ‖w.Q‖ ≤ (N:ℝ)/2)
    {F : Op N} (h : w.H = ((a/(2*N):ℝ):ℂ) • (w.Q*w.Q) + F) (t : ℝ) :
    energy w β a (amplitude w β a t) ≤
      2*(price β |a| * (thermal w.H (F*w.A-w.A*F) β +
        thermal w.H (star (F*w.A-w.A*F)) β) + |t| * thermal w.H (F*w.A-w.A*F) β)^2 := by
  apply (motion_energy _ _ _ _).trans
  rw [commutator_of_split h]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (add_nonneg hs_nonneg (mul_nonneg (abs_nonneg _) thermal_nonneg))
    (add_le_add (transport hn hβ hQ h) le_rfl) 2) (by norm_num)

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
