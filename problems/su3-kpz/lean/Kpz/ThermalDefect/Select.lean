import Kpz.ThermalDefect.LinearResponse

/-!
# Compression to a single matrix entry of the register

Only the physical probe is moved. Consequently every pair of register
indices is transformed by the same linear operation. We retain a trivial
register to express this operation using the original construction.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.Operator ContDiff Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

variable {d n : ℕ} [NeZero d] {ι κ μ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
  {X : Term ι d} {Y : Term κ d} {Z : Term μ d}

open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy
variable {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows}

variable {F : ℝ → Term ι d} {H : ℝ → Term κ d}


variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def select (a b : ι) : PairM ι A →ₗ[ℂ] PairM Unit A :=
  (siteHom Unit A).toLinearMap.comp (registerBlock a b)

omit [Fintype ι] [DecidableEq ι] in
lemma select_apply (a b : ι) (X : PairM ι A) (x y : A) (u v : Unit) :
    select a b X (u,x) (v,y) = X (a,x) (b,y) := by
  change siteHom _ _ _ _ _ = _
  rw [siteHom_apply, kronecker_apply, Matrix.one_apply, ite_eq_left (Subsingleton.elim _ _), one_mul]
  rfl

def withProbe (a b : ι) : PairM (ι × B) A →ₗ[ℂ] PairM (Unit × B) A where
  toFun X := fun x y => X ((a,x.1.2),x.2) ((b,y.1.2),y.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
lemma withProbe_apply (a b : ι) (X : PairM (ι × B) A) (x y : A) (i j : B) (u v : Unit) :
    withProbe a b X ((u,i),x) ((v,j),y) = X ((a,i),x) ((b,j),y) := rfl

omit [NeZero d] [NeZero m] in
lemma select_right (a b : ι) (X : PairM (ι × Fin d) (Cfg d m)) (P : PairM (Fin d) (Cfg d m)) :
    withProbe a b (X * eB2 ι P) = withProbe a b X * eB2 Unit P := by
  ext ⟨⟨u,i⟩,x⟩ ⟨⟨v,j⟩,y⟩
  simp [withProbe_apply, Matrix.mul_apply, Fintype.sum_prod_type, eB2_apply]

omit [NeZero d] [NeZero m] in
lemma select_left (a b : ι) (X : PairM (ι × Fin d) (Cfg d m)) (P : PairM (Fin d) (Cfg d m)) :
    withProbe a b (eB2 ι P * X) = eB2 Unit P * withProbe a b X := by
  ext ⟨⟨u,i⟩,x⟩ ⟨⟨v,j⟩,y⟩
  simp [withProbe_apply, Matrix.mul_apply, Fintype.sum_prod_type, eB2_apply]

omit [NeZero d] [NeZero m] in
lemma select_initial (a b : ι) (X : Term ι d) :
    withProbe a b (auxHom _ (Cfg d m) X) = auxHom _ _ (select a b X) := by
  ext ⟨⟨u,i⟩,x⟩ ⟨⟨v,j⟩,y⟩
  change auxHom _ _ X ((a,i),x) ((b,j),y) = _
  rw [auxHom_apply,auxHom_apply, kronecker_apply,kronecker_apply, select_apply]

omit [NeZero d] [NeZero m] in
lemma select_final (a b : ι) (U : PairM ι (Cfg d m)) :
    withProbe a b (eA2 (Fin d) U) = eA2 (Fin d) (select a b U) := by
  ext ⟨⟨u,i⟩,x⟩ ⟨⟨v,j⟩,y⟩
  change eA2 (Fin d) U ((a,i),x) ((b,j),y) = _
  rw [eA2_apply,eA2_apply,select_apply]

omit [NeZero d] in
lemma select_moved (a b : ι) (Q : RationalSquare V) (m : ℕ) [NeZero m]
    (F : ℝ → Term ι d) :
    (fun t => withProbe a b (Probe.moved Q (0:Fin m) m F t)) =
      Probe.moved Q 0 m (fun t => select a b (F t)) := by
  funext t
  rw [Probe.moved,Probe.moved,Ad,Ad,← eB2_conjTranspose,← eB2_conjTranspose,
    select_right,select_left,select_initial]

lemma select_coefficient (a b : ι) (Q : RationalSquare V) (hf : Smooth F) (hn : n < m) :
    select a b (coefficient Q m F n) =
      coefficient Q m (fun t => select a b (F t)) n := by
  have hs : Smooth (fun t => select a b (F t)) :=
    smooth_linear ((select a b).restrictScalars ℝ) hf
  apply Probe.first_injective (β:=Fin d)
  rw [← moved_eq Q hs hn, ← select_final, ← moved_eq Q hf hn, ← select_moved]
  exact (iterated_linear ((withProbe a b).restrictScalars ℝ) (Probe.smooth_moved Q hf _ _) n 0).symm

end Kpz.ThermalDefect
