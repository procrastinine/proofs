import Kpz.Fluctuation.BlockGain

/-!
# Two consecutive sweeps

The final register for a sweep over two intervals is the register
obtained by using the first interval as part of the initial register
for the second one. The reindexing below preserves all trace norms.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

variable {k n : ℕ} {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

def joinSites (α : Type) [Fintype α] [DecidableEq α] (d k n : ℕ) :
    Mat ((α × Cfg d k) × Cfg d n) ≃ₐ[ℂ] Mat (α × Cfg d (k+n)) :=
  Matrix.reindexAlgEquiv ℂ ℂ (eXg α).symm

omit [Nonempty α] in
lemma join_apply (A : Mat ((α × Cfg d k) × Cfg d n)) (a b : α) (x y : Cfg d (k+n)) :
    joinSites α d k n A (a,x) (b,y) = A
      ((a,fun i => x (Fin.castAdd n i)),fun j => x (Fin.natAdd k j))
      ((b,fun i => y (Fin.castAdd n i)),fun j => y (Fin.natAdd k j)) := by
  change A (eXg α (a,x)) (eXg α (b,y)) = _
  rw [eXg_apply,eXg_apply]

omit [Nonempty α] [NeZero d] in
lemma join_aux (A : Mat (α × Cfg d k)) :
    joinSites α d k n (auxHom _ _ A) = xE α n A := rfl

omit [Nonempty α] in
lemma join_append (A : Pair ((α × Cfg d k) × Cfg d n) d) :
    joinSites α d k (n+1) (attach _ _ _ A) =
      attach α d (k+n) (Cut.extend (Fin d) (joinSites α d k n).toAlgHom A) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  rw [join_apply,attach_apply,attach_apply,Cut.extend_entry]
  rfl

omit [Nonempty α] [NeZero d] in
lemma extend_compose (f : Mat α →ₐ[ℂ] Mat β) (g : Mat β →ₐ[ℂ] Mat γ)
    (A : Pair α d) :
    Cut.extend (Fin d) g (Cut.extend (Fin d) f A) = Cut.extend (Fin d) (g.comp f) A := by
  apply ext_ent
  intro i j
  rfl

omit [Nonempty α] [NeZero d] in
lemma sweep_zero (G : Gate α d) (A : Mat α) : sweepHom G 0 A = auxHom _ _ A := by
  rw [sweepHom_apply,show G.Ug (r:=0) = 1 from rfl,conjTranspose_one,one_mul,mul_one]

omit [Nonempty α] in
theorem sweep_join (G : Gate α d) (k n : ℕ) (A : Mat α) :
    joinSites α d k n (sweepHom (past G k) n (sweepHom G k A)) = sweepHom G (k+n) A := by
  induction n generalizing A with
  | zero =>
    rw [sweep_zero,join_aux]
    ext ⟨a,x⟩ ⟨b,y⟩
    rw [xE,Finite.embA_apply,eXg_apply,eXg_apply,
      ite_eq_left (Subsingleton.elim _ _),mul_one]
    rfl
  | succ n ih =>
    have he : (joinSites α d k n).toAlgHom.comp ((sweepHom (past G k) n).comp
        (sweepHom G k)) = sweepHom G (k+n) :=
      AlgHom.ext ih
    refine Eq.trans ?_ (sweep_extra G (k+n) A).symm
    rw [sweep_extra,join_append]
    have hp : (past G k).R = Cut.extend (Fin d) (sweepHom G k) G.R := rfl
    rw [hp,Cut.extend_adj _ (sweepHom_adj G k),← Cut.extend_auxHom,
      ← map_mul,← map_mul,extend_compose (sweepHom G k),extend_compose,he]

omit [Nonempty α] in
lemma past_join (G : Gate α d) (k n : ℕ) :
    placed (joinSites α d k n).toAlgHom (entries (past (past G k) n)) =
      entries (past G (k+n)) :=
  funext fun i => funext fun j => sweep_join G k n (entries G i j)

end Kpz.Fluctuation
