import Kpz.ThermalCorrected.NeutralField
import Kpz.ThermalCorrected.FieldBond

/-!
# The corrected charge in a commuting field

Adding the field to the last site completes the sum over all sites.
This sum commutes with the original charge, so the coefficient of
the end spins stays the same.
-/

noncomputable section
namespace Kpz.ThermalTransport.FiniteRow

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian
open Kpz.Yangian.Corrected.Window SpinMoment Kpz.ThermalState.Block
open Matrix Finset Filter Topology
open scoped Kronecker Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n m r : ℕ} [NeZero d] {S : Cartesian (One d)} {η : Bond d}
  {γ : Type} [Fintype γ] [DecidableEq γ] {P : Pattern S γ} {f : Completion S} {κ : ℝ}

namespace Pattern.Neutral
variable {p : One d} (hp : P.Neutral p)

/-- The field on the last site completes the contribution from the bonds. -/
def complete (f : Completion S) (x : ℝ) : Completion S where
  first := f.first
  last := f.last + (x:ℂ) • p
  first_herm := f.first_herm
  last_herm := by rw [conjTranspose_add,conjTranspose_smul,hp.real,f.last_herm,Complex.star_def,Complex.conj_ofReal]
  first_spin := f.first_spin
  last_spin i := (f.last_spin i).add_left ((hp.spin i).smul_left _)

omit [Fintype γ] [DecidableEq γ] in
theorem complete_sum (η : Bond d) (f : Completion S) (x : ℝ) (n : ℕ) :
    (affineBond η (fieldBond hp.real) x).HZ 0 (n+1) + (hp.complete f x).ends n 0 (n+1) =
    η.HZ 0 (n+1) + f.ends n 0 (n+1) + (x:ℂ) • sumSpin p (n+1) := by
  have h (q : One d) : siteOp n (n+1-1) q = loc (Fin.last n) q := by
    rw [Nat.add_sub_cancel,siteOp,dite_eq_left (Nat.lt_succ_self _)]
    rfl
  rw [affineBond_HZ,fieldBond_HZ,Completion.ends,Completion.ends,h,h,sumSpin,Fin.sum_univ_castSucc]
  simp only [complete,loc_add,loc_smul,smul_add]
  abel

omit [DecidableEq γ] in
theorem boundary (hB : P.Boundary η f κ m) (x : ℝ) :
    P.Boundary (affineBond η (fieldBond hp.real) x) (hp.complete f x) κ m := by
  intro k hk a
  rw [hp.complete_sum,← hB k hk a]
  have ht := (hp.corrected (k+1) (P.inside (k+1)) a).smul_left (x:ℂ)
  rw [spinDeriv,Matrix.add_mul,Matrix.mul_add,ht.eq,add_sub_add_right_eq_sub]

omit [Fintype γ] [DecidableEq γ] in
theorem isotropic (hη : Isotropic η S) (x : ℝ) :
    Isotropic (affineBond η (fieldBond hp.real) x) S :=
  affineBond_isotropic hη (fun i => fieldBond_conserves hp.real (hp.spin i)) x

end Pattern.Neutral
end Kpz.ThermalTransport.FiniteRow
