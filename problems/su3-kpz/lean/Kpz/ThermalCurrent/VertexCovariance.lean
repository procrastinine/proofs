import Kpz.ThermalCurrent.VertexSupport
import Kpz.ThermalCurrent.VertexDegree
import Kpz.ThermalRegister.CurrentCovariance

/-!
# Rotation covariance of selected scattering

The commutator with total spin passes through a selected sweep and
through every partial trace. Each projected difference of a current
therefore remains in the adjoint representation.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Sparse

variable {R : Gate α d} {E S U : Finset (Fin n)} {i : Fin n}
    {X : Obs d n} {Y : Joint α d n}

open Kpz.Rows.Finite

variable {Q : Fin N → Obs d n}

/-- Only the infinitesimal rotation law is needed for covariance.
The register can contain several irreducible representations. -/
structure SpinRotation (R : Gate α d) (V : Rep G (Fin d)) where
  T : Fin N → Matrix α α ℂ
  herm : ∀ i, (T i)ᴴ = T i
  rotate : ∀ b, Commute R.R (auxHom α (Fin d) (T b) + siteHom α (Fin d) (V.T b))

def generator (hr : SpinRotation R V) (n : ℕ) (a : Fin N) :=
  auxHom α _ (hr.T a) + siteHom α _ (Block.sumSpin (V.T a) n)

theorem comm_generator (hr : SpinRotation R V) (i : Fin n) (a : Fin N) :
    Commute (R.Rg i) (generator hr n a) := by
  unfold generator Block.sumSpin
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),map_add,
    ← add_assoc,map_sum]
  have hc := (hr.rotate a).map (thA i)
  rw [map_add,thA_aux,thA_site] at hc
  refine Commute.add_right hc ?_
  rw [commute_iff_eq, Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j hj =>
    (R.commute_siteHom_Rg (loc_comm_eu (Finset.mem_erase.mp hj).1 (V.T a))).1.symm.eq

theorem ad_pass (hr : SpinRotation R V) (E : Finset (Fin n)) (Y : Joint α d n) (a : Fin N) :
    adM (generator hr n a) (pass R E Y) = pass R E (adM (generator hr n a) Y) := by
  induction E using Finset.induction_on_min with
  | empty => rw [pass_empty,pass_empty]
  | insert i E hi ih =>
    have hc := comm_generator hr i a
    have hh : (generator hr n a)ᴴ = generator hr n a := by
      simp only [generator,Block.sumSpin,conjTranspose_add,conjTranspose_auxHom,
        conjTranspose_siteHom,conjTranspose_sum,conjTranspose_loc,hr.herm,V.herm]
    have h := congrArg Matrix.conjTranspose hc.eq
    rw [conjTranspose_mul,conjTranspose_mul,hh] at h
    rw [pass_next R hi,pass_next R hi,ad_mul,ad_mul,ad_eq_zero h,ad_eq_zero hc.symm.eq,
      Matrix.zero_mul,zero_add,Matrix.mul_zero,add_zero,ih]

theorem ad_sweep (hr : SpinRotation R V) (E : Finset (Fin n)) (X : Obs d n) (a : Fin N) :
    adM (Block.sumSpin (V.T a) n) (sweep R E X) =
      sweep R E (adM (Block.sumSpin (V.T a) n) X) := by
  have hi : adM (generator hr n a) (siteHom α _ X) =
      siteHom α _ (adM (Block.sumSpin (V.T a) n) X) := by
    rw [generator,ad_apply,ad_apply,map_sub,map_mul,map_mul,Matrix.add_mul,Matrix.mul_add,
      aux_site_comm,add_sub_add_left_eq_sub]
  have ho (Y : Joint α d n) : adM (Block.sumSpin (V.T a) n) (ptrA Y) =
      ptrA (adM (generator hr n a) Y) := by
    rw [← ptrAL_apply (adM (generator hr n a) Y),ad_apply,ad_apply,
      generator,Matrix.add_mul,Matrix.mul_add,map_sub,map_add,map_add]
    simp only [ptrAL_apply,ptrA_aux_mul,ptrA_siteHom_mul,ptrA_mul_siteHom,add_sub_add_left_eq_sub]
  rw [sweep_pass,sweep_pass,ho,ad_pass hr,hi]

theorem Adjoint.sweep (hq : Adjoint V Q) (hr : SpinRotation R V) (E : Finset (Fin n)) :
    Adjoint V (fun a => Sparse.sweep R E (Q a)) := by
  intro a b
  rw [ad_sweep hr,hq a b,map_smul,map_sum]
  simp only [map_smul]

theorem Adjoint.power (hq : Adjoint V Q) (hr : SpinRotation R V) (E : Finset (Fin n)) (k : ℕ) :
    Adjoint V (fun a => Sparse.power R (Q a) k E) := by
  induction k with
  | zero => exact hq
  | succ k ih =>
    simp only [power_next]
    exact ih.sweep hr E


theorem current_adjoint [NeZero d] {η : Bond d} {x : ℕ}
    (hi : ∀ a, η.Conserves (V.T a)) (hx : x+2 ≤ n) :
    Adjoint V (Turn.currents η V n x) := by
  intro a b
  rw [Turn.currents,Kpz.ThermalRegister.current_ad (hi a) hx,ad_apply,V.comm]
  have hh : ∀ q : One d, η.jcur2 (Complex.I • q) = Complex.I • η.jcur2 q := by
    intro q
    rw [Bond.jcur2,Bond.jcur2,loc_smul,mul_smul_comm,smul_mul_assoc,← smul_sub]
  rw [hh,map_smul]
  congr 1
  simp only [Turn.currents,Bond.jcur2,loc_sum,loc_smul,Finset.mul_sum,Finset.sum_mul,
    mul_smul_comm,smul_mul_assoc,← Finset.sum_sub_distrib,← smul_sub,Finset.smul_sum,
    map_sum,map_smul,smul_comm Complex.I]

end Sparse
end Kpz.ThermalCurrent
