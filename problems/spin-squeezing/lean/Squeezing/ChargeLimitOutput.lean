module

public import Squeezing.ChargeLimitSign

@[expose] public section

/-!
# A charge phase and its collective spin measurement
-/

noncomputable section
namespace Squeezing.ChargeLimit
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity hiding prepared
open Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
open GibbsSymmetry Exchange FieldRotation HybridProduct SignedReadout ThermalTail SpinBath OAT
open Filter
open scoped Topology
variable {N : ℕ} {σ L R A B G T U F H : Op N} {p x h s t b z C u v q : ℝ}

open DiffuseSpin (product_density detector detector_sq detector_pos detector_plane)
variable {a c y r w : ℝ}
open Axial (profile profile_apply profile_symmetric)
variable {f g : ℝ → ℝ}
open DiffuseSpin (output_centered)
open ChargeWave (phase norm_phase phase_add)

def phased (f : ℝ → ℝ) (m : ℝ) := ChargeWave.phase (-f m)

@[simp] theorem phased_unit (f : ℝ → ℝ) (m : ℝ) : ‖phased f m‖ = 1 := norm_phase _

abbrev shaped (N : ℕ) (f : ℝ → ℝ) (p : ℝ) := DiffuseSpin.output (profile N f) p 1

theorem shaped_centered (hn : 2 ≤ N) (hf : ∀ x, f (-x) = f x) (hp : 0 ≤ p) (hb : p ≤ 1) :
    Centered (shaped N f p) := by
  apply output_centered hn (profile_symmetric N f) (Axial.profile_charge N f) _ hp hb
  intro w
  apply PiLp.ext
  intro x
  rw [Parity.allX_apply,profile_apply,profile_apply,Parity.allX_apply,ChargeWave.spin_complement,
    neg_div,hf]

theorem shaped_pure (N : ℕ) (f : ℝ → ℝ) :
    shaped N f 1 = projector (ChargeWave.state N (phased f)) := by
  rw [shaped,DiffuseSpin.output,←GraphCost.initial,evolve_projector,GraphCost.propagator_eq,ChargeWave.evolution]
  rw [show ChargeWave.wave f 1 = phased f by funext m; simp [ChargeWave.wave,phased]]

theorem shaped_mixed (N : ℕ) (f : ℝ → ℝ) (p : ℝ) :
    shaped N f p = dephase p (shaped N f 1) := by
  have he : propagator (profile N f) 1 =
      diagonal (fun x : Config N => phased f (SpinBath.bathCharge x / 2)) := by
    apply ContinuousLinearMap.ext
    intro w
    rw [GraphCost.propagator_eq]
    apply PiLp.ext
    intro x
    refine (Protection.diagonal_coordinate _ (EuclideanSpace.proj x)
      ((f (SpinBath.bathCharge x / 2)):ℂ) (fun _ => rfl) w 1).trans ?_
    rw [diagonal_apply,phased,ChargeWave.phase,Complex.ofReal_one,one_mul,Complex.ofReal_neg,
      neg_mul,mul_neg]
    rfl
  rw [shaped,shaped,DiffuseSpin.output,DiffuseSpin.output,he,←GraphCost.initial,dephase_diagonal,dephase_initial]

theorem shaped_signal (N : ℕ) (f : ℝ → ℝ) (p : ℝ) :
    magnetization (shaped N f p) =
      p * (2/N * expval (jx N) (ChargeWave.state N (phased f))) := by
  rw [shaped_mixed,from_sign_magnetization,shaped_pure,magnetization,mean,projector_trace]
  rfl

theorem shaped_noise (hn : 2 ≤ N) (hf : ∀ x, f (-x) = f x)
    (hp : 0 ≤ p) (hb : p ≤ 1) (b : ℝ) :
    detector (shaped N f p) 1 (-(p*b)) ^ 2 =
      1-p^2 + p^2 * (4/N * avg N (fun m => ‖ChargeWave.read N (phased f) 1 (-b) m‖^2)) := by
  have d := shaped_centered hn hf hp hb
  rw [shaped_mixed] at d ⊢
  have e := shaped_centered hn hf (show (0:ℝ) ≤ 1 by norm_num) le_rfl
  rw [from_sign_readout e d,detector_sq e.positive,shaped_pure,mean,projector_trace,
    sq (transverse N 1 (-b)),mul_apply_eq_comp,←transverse_symmetric,ChargeWave.transverse_state,
    inner_self_eq_norm_sq_to_K]
  rw [←RCLike.ofReal_pow,ChargeWave.norm_sq]
  rfl

end Squeezing.ChargeLimit
