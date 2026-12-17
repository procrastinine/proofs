import Kpz.ThermalCurrent.VertexLast
import Kpz.ThermalCurrent.VertexRegular
import Kpz.ThermalState.Dual

/-!
# Register regularity through an elementary vertex

The total generator commutes with the gate. Moving each register
derivative onto the physical generator bounds all iterated
commutators using only the physical dimension.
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

variable {D M : ℝ}


def gen (A : Rep G α) (d n : ℕ) (a : Fin N) : Joint α d n :=
  auxHom α _ (A.T a)

def deg (V : Rep G (Fin d)) := 2 * Turn.cost V

theorem deg_nonneg (V : Rep G (Fin d)) : 0 ≤ deg V :=
  mul_nonneg (by norm_num) (Turn.cost_nonneg _)

theorem Regular.spin (A : Rep G α) (X : Obs d n) :
    Regular (gen A d n) 0 ‖X‖ (siteHom α _ X) :=
  (Regular.constant (fun _ => aux_site_comm _ _)).mono le_rfl (norm_siteHom _ _)

theorem rotation_at (hr : Rotates R A V) (i : Fin n) (a : Fin N) :
    Commute (R.Rg i) (gen A d n a + siteHom α _ (loc i (V.T a))) := by
  have h := (hr a).map (thA i)
  rw [map_add,thA_aux,thA_site] at h
  exact h

theorem move_word {τ : Type} [Fintype τ] [DecidableEq τ]
    {T : Fin N → Matrix τ τ ℂ} {P : Matrix τ τ ℂ}
    (hc : ∀ a, Commute (T a) P) (l : List (Fin N)) (X : Matrix τ τ ℂ) :
    derivWord T l (adM P X) = adM P (derivWord T l X) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [derivWord_cons,derivWord_cons,ih,ad_comm (hc a).eq]

variable [NeZero d]

theorem spin_cost (α : Type) [Fintype α] [DecidableEq α] (V : Rep G (Fin d))
    (i : Fin n) (a : Fin N) :
    2 * ‖siteHom α _ (loc i (V.T a))‖ ≤ deg V := by
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact ((norm_siteHom _ _).trans (Kpz.Experiment.norm_loc_op_le _ _)).trans
    (Finset.single_le_sum (f := fun b => ‖V.T b‖) (fun _ _ => norm_nonneg _) (mem_univ a))

theorem regular_of_covariant (i : Fin n)
    (h : ∀ a, Commute Y (gen A d n a + siteHom α _ (loc i (V.T a)))) :
    Regular (gen A d n) (deg V) ‖Y‖ Y := by
  refine ⟨deg_nonneg _,fun l => ?_⟩
  induction l using List.reverseRecOn with
  | nil => simp [derivWord_nil]
  | append_singleton l a ih =>
    have he : adM (gen A d n a) Y = -adM (siteHom α _ (loc i (V.T a))) Y := by
      have hz := ad_eq_zero (h a).symm.eq
      rw [ad_apply,Matrix.add_mul,Matrix.mul_add] at hz
      rw [← add_eq_zero_iff_eq_neg,ad_apply,ad_apply]
      refine Eq.trans ?_ hz
      abel
    rw [derivWord_last,he,map_neg,norm_neg,
      move_word (T:=gen A d n) (fun b => aux_site_comm _ _),List.length_append,
      List.length_singleton,pow_succ',mul_assoc]
    exact (Turn.ad_bound _ _).trans (mul_le_mul (spin_cost _ _ _ _) ih (norm_nonneg _)
      (deg_nonneg _))

variable [Nonempty α]

theorem regular_gate (hr : Rotates R A V) (i : Fin n) :
    Regular (gen A d n) (deg V) 1 (R.Rg i) :=
  (regular_of_covariant i (rotation_at hr i)).mono le_rfl (norm_unitary (R.Rg_unitary i).1).le

theorem regular_gate_star (hr : Rotates R A V) (i : Fin n) :
    Regular (gen A d n) (deg V) 1 (R.Rg i)ᴴ := by
  have he : ‖(R.Rg i)ᴴ‖ = 1 := by
    rw [l2_opNorm_conjTranspose,norm_unitary (R.Rg_unitary i).1]
  refine (regular_of_covariant (A:=A) (V:=V) (Y:=(R.Rg i)ᴴ) i ?_).mono le_rfl he.le
  intro a
  have h := congrArg Matrix.conjTranspose (rotation_at hr i a).eq
  rw [conjTranspose_mul, conjTranspose_mul] at h
  simp only [gen,conjTranspose_add,conjTranspose_auxHom,conjTranspose_siteHom,
    conjTranspose_loc,A.herm,V.herm] at h
  exact h.symm

end Sparse
end Kpz.ThermalCurrent
