import Kpz.ThermalVertex.Poincare
import Kpz.ThermalCurrent.VertexPartial

/-!
# The algebra at a fresh physical site

In an irreducible spin, commutation with the infinitesimal generators
at one site implies commutation with every matrix there, even in the
presence of an arbitrary auxiliary register.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n}

def sliceAt (i : Fin n) (x y : Cfg d n) (Q : Mat (Cfg d n)) : One d :=
  Matrix.of fun p q => Q (Function.update x i p) (Function.update y i q)

theorem slice_ext {X Y : Mat (Cfg d n)} (i : Fin n)
    (h : ∀ x y, sliceAt i x y X = sliceAt i x y Y) : X = Y := by
  ext x y
  have he := congrFun (congrFun (h x y) (x i)) (y i)
  simpa only [sliceAt,Matrix.of_apply,Function.update_eq_self] using he

theorem slice_l (i : Fin n) (x y : Cfg d n) (U : One d) (Q : Mat (Cfg d n)) :
    sliceAt i x y (loc i U * Q) = U * sliceAt i x y Q := by
  ext p q
  rw [Matrix.mul_apply]
  simp only [sliceAt,Matrix.of_apply,loc_mul_apply,Function.update_self,Function.update_idem]

theorem slice_r (i : Fin n) (x y : Cfg d n) (Q : Mat (Cfg d n)) (U : One d) :
    sliceAt i x y (Q * loc i U) = sliceAt i x y Q * U := by
  ext p q
  rw [Matrix.mul_apply]
  simp only [sliceAt,Matrix.of_apply,mul_loc_apply,Function.update_self,Function.update_idem]

theorem free_site (hm : VertexOff V i M) (U : One d) :
    Commute M (siteHom α (Cfg d n) (loc i U)) := by
  apply ext_blocks
  intro a b
  rw [block_r,block_l]
  apply slice_ext i
  intro x y
  obtain ⟨z,hz⟩ := V.irred (sliceAt i x y (block a b M)) (by
    intro c
    have he := congrArg (block a b) (hm c).eq
    rw [block_r,block_l] at he
    rw [← slice_r,← slice_l,he])
  rw [slice_r,slice_l,hz,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]

end Kpz.ThermalVertex
