import Kpz.ThermalTransport.CurrentMean
import Kpz.ThermalTransport.InteriorDecay
import Kpz.ThermalCurrent.CorrelationSplit

/-!
# Conditional current correlations across a cut

When a test precedes a current in a sweep, averaging the suffix
produces an operator on the incoming register. When the test follows
the current, independence of the two factors gives an exact product.
A test on the same side as the current sees only the incoming register
state from the opposite side.
-/

noncomputable section
open Matrix Kpz.Setting Kpz.Rows Kpz.Rows.Finite Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.Yangian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.Auxiliary

variable {d n m : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (R : Gate α d) (P : Obs d n) (D : Obs d m)

def swept (X : Obs d n) : Joint α d n := R.Ugᴴ * siteHom α _ X * R.Ug

theorem swept_front (X : Obs d n) (m : ℕ) :
    swept R (front n m X) = pad (n+m) 0 (swept R X) := by
  rw [swept,swept,pad_mul _ _ (by omega : 0+n ≤ n+m),pad_mul _ _ (by omega : 0+n ≤ n+m),
    pad_star,pad_prefix R (by omega),pad_site]
  exact (clip_right R (prefix_before _) (by omega)).symm

theorem swept_back (n : ℕ) (Y : Obs d m) :
    swept R (back n m Y) = extendLeft R (n+m) n (swept R Y) := by
  rw [swept,swept,extendLeft_full R _ le_rfl,pad_site,R.Uk_eq_Ug]

theorem TcU_front (X : Obs d n) (m : ℕ) :
    R.TcU (front n m X) = front n m (R.TcU X) := by
  change ptrA (swept R _) = _
  rw [swept_front,ptrA_pad]
  rfl

theorem separate_test (X : Obs d m) (Y : Obs d n) :
    ntr (tensor P D * ((back n m X)ᴴ * R.TcU (front n m Y))) =
      ntr (P * R.TcU Y) * ntr (D * Xᴴ) := by
  rw [TcU_front,back,← Kpz.Experiment.pad_adjoint,
    (commute_parts _ _).symm.eq,tensor_front_back]

/-- A test to the left only probes the register left behind by averaging
the current. -/
theorem transmit_test (X : Obs d n) (Y : Obs d m) (hd : ntr D = 1) :
    ntr (tensor P D * ((front n m X)ᴴ * R.TcU (back n m Y))) =
    ntr (tensor P D * ((front n m X)ᴴ *
      front n m (ptrA (registerSweep R (contract D (swept R Y)) n)))) := by
  have he : probe (pad (n+m) 0 (siteHom α _ X)) (swept R (back n m Y)) (tensor P D) =
      probe (siteHom α _ X) (registerSweep R (contract D (swept R Y)) n) P := by
    rw [probe_eq,swept_back,extendLeft_eq,← pad_prefix R (by omega : n ≤ n+m),
      ← pad_star,← pad_star,← Matrix.mul_assoc,← Matrix.mul_assoc,
      ← pad_mul _ _ (by omega : 0+n ≤ n+m),contract_parts,probe_eq,registerSweep]
    simp only [Matrix.mul_assoc]
  change ntr (_ * ptrA ((pad (n+m) 0 (siteHom α _ X))ᴴ * _)) =
    ntr (_ * ptrA ((siteHom α _ X)ᴴ * _)) at he
  rw [pad_site,conjTranspose_siteHom,ptrA_siteHom_mul,conjTranspose_siteHom,
    ptrA_siteHom_mul] at he
  conv_rhs => rw [front,← Kpz.Experiment.pad_adjoint,← front_mul,tensor_front _ _ _ hd]
  exact he

omit [Nonempty α] in
theorem extend_site (n : ℕ) (X : Obs d m) :
    extendLeft R (n+m) n (siteHom α _ X) = siteHom α _ (back n m X) := by
  have hc := R.commute_Uk (r := n+m) (x := siteHom α _ (back n m X)) n
    (fun i hi => R.commute_siteHom_Rg (fun a b => pad_after X i hi a b))
  rw [extendLeft_eq,pad_site,← hc.2.eq,Matrix.mul_assoc,(R.Uk_unitary _).1,Matrix.mul_one]

theorem incoming_test (X Y : Obs d m) :
    ntr (tensor P D * ((back n m X)ᴴ * R.TcU (back n m Y))) =
      ntr (contract P (registerSweep R (contract D (siteHom α _ Xᴴ * swept R Y)) n)) := by
  change ntr (_ * (_ * ptrA (swept R _))) = _
  rw [← ptrA_siteHom_mul,← conjTranspose_siteHom,← extend_site R,swept_back,extend_pair,
    ← contract_ntr,contract_extend,conjTranspose_siteHom]

end Kpz.ThermalTransport.Auxiliary
