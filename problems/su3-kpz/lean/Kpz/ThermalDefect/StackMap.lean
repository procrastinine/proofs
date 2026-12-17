import Kpz.ThermalDefect.Spectator

/-!
# Moving a physical probe past the second register

The second register sees the same Yang--Baxter identity after the
first register is attached. The observation is independent of the
order of the derivatives that will be taken later.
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


variable {R : Gate κ d} {K : ℝ → Term κ d}

def aside (ι κ B C : Type) : ((ι × κ) × B) × C ≃ ((κ × B) × C) × ι where
  toFun x := (((x.1.1.2,x.1.2),x.2),x.1.1.1)
  invFun x := (((x.2,x.1.1.1),x.1.1.2),x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [NeZero d] [NeZero m] in
lemma aside_source (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Term κ d) :
    embA (aside ι κ (Fin d) (Cfg d m)) (auxHom _ _ Y) = auxHom _ _ (gB ι Y) := by
  ext ⟨⟨⟨a,b⟩,x⟩,i⟩ ⟨⟨⟨a',b'⟩,y⟩,j⟩
  rw [embA_apply,auxHom_apply,auxHom_apply,kronecker_apply,kronecker_apply,gB_apply]
  by_cases ht : a = a' <;> simp [aside, Matrix.one_apply, ht]

omit [NeZero d] [NeZero m] in
lemma aside_row (ι : Type) [Fintype ι] [DecidableEq ι] (Z : PairM κ (Cfg d m)) :
    embA (aside ι κ (Fin d) (Cfg d m)) (eA2 (Fin d) Z) =
      eA2 (Fin d) (eB2 ι Z) := by
  ext ⟨⟨⟨a,b⟩,x⟩,i⟩ ⟨⟨⟨a',b'⟩,y⟩,j⟩
  rw [embA_apply]
  simp [aside,eA2_apply,eB2_apply]
  split_ifs <;> simp_all

omit [NeZero d] [NeZero m] in
lemma aside_probe (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Z : PairM (Fin d) (Cfg d m)) :
    embA (aside ι κ (Fin d) (Cfg d m)) (eB2 κ Z) = eB2 (ι × κ) Z := by
  ext ⟨⟨⟨a,b⟩,x⟩,i⟩ ⟨⟨⟨a',b'⟩,y⟩,j⟩
  rw [embA_apply]
  simp [aside,eB2_apply,ite_and]
  split_ifs <;> simp_all

omit [NeZero d] in
theorem probe_crosses (h : Intertwines Q R K) (m : ℕ) [NeZero m] (t : ℝ) :
    auxHom _ (Cfg d m) (K t) * eA2 (Fin d) R.Ug * eB2 κ (walk Q 0 m t) =
      eB2 κ (walk Q 0 m t) * eA2 (Fin d) R.Ug * auxHom _ (Cfg d m) (K t) := by
  have he := (Periodic.interchange (K t) (fun _ => R.R) (fun _ => Q.R t)
    (segment_nodup (0 : Fin m) le_rfl) (fun _ _ => h.braid t)).eq
  rw [walk, ← homogeneous]
  simpa only [segment_full, Matrix.mul_assoc] using he

omit [NeZero d] in
theorem probe_second (ι : Type) [Fintype ι] [DecidableEq ι]
    (h : Intertwines Q R K) (m : ℕ) [NeZero m] (t : ℝ) :
    auxHom _ (Cfg d m) (gB ι (K t)) * eA2 (Fin d) (eB2 ι R.Ug) *
      eB2 (ι × κ) (walk Q 0 m t) =
    eB2 (ι × κ) (walk Q 0 m t) * eA2 (Fin d) (eB2 ι R.Ug) *
      auxHom _ (Cfg d m) (gB ι (K t)) := by
  have he := congrArg (embA (aside ι κ (Fin d) (Cfg d m))) (probe_crosses h m t)
  simpa only [map_mul, aside_source, aside_row, aside_probe] using he

omit [NeZero d] [NeZero m] in
theorem source_left (X : Term ι d) (Z : PairM κ (Cfg d m)) :
    Commute (eA2 (Fin d) (eB2 ι Z)) (auxHom _ _ (gA κ X)) := by
  unfold Commute SemiconjBy
  ext ⟨⟨⟨a,b⟩,x⟩,i⟩ ⟨⟨⟨a',b'⟩,y⟩,j⟩
  simp [auxHom_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, eA2_apply,eB2_apply,gA_apply,mul_comm]

omit [NeZero d] [NeZero m] in
theorem source_right (Y : Term κ d) (Z : PairM ι (Cfg d m)) :
    Commute (auxHom _ _ (gB ι Y)) (eA2 (Fin d) (eA2 κ Z)) := by
  unfold Commute SemiconjBy
  ext ⟨⟨⟨a,b⟩,x⟩,i⟩ ⟨⟨⟨a',b'⟩,y⟩,j⟩
  simp [auxHom_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply,eA2_apply,gB_apply,mul_comm]

end Kpz.ThermalDefect
