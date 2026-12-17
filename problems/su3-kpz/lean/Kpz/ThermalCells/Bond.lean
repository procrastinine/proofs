import Kpz.ThermalCells.Configuration

/-!
# A common bond for a finite-range interaction

A translated Hermitian term is specified on every ring. We require
only that its image under algebra homomorphisms depends on their
action on the m consecutive sites in its support. Evaluating the term
on two cells then constructs a single bond valid on every larger ring.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast
open scoped Kronecker Matrix.Norms.Operator ContDiff

namespace Kpz.Yangian

open Periodic

namespace Cells

variable {d m L M N : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

def twoMap (d m : ℕ) : ChainOp d (m*2) ≃ₐ[ℂ] Two (d^m) :=
  (cellMap d m 2).trans (Matrix.reindexAlgEquiv ℂ ℂ (cfgEquiv (d^m))).symm

lemma twoMap_star (W : ChainOp d (m*2)) :
    (twoMap d m W)ᴴ = twoMap d m Wᴴ := by
  change (Matrix.reindex (cfgEquiv (d^m)).symm (cfgEquiv (d^m)).symm
      (Matrix.reindex (pack d m 2) (pack d m 2) W))ᴴ = _
  rw [Matrix.conjTranspose_reindex, Matrix.conjTranspose_reindex]
  rfl

lemma twoMap_left (a : Fin m) (A : One d) :
    twoMap d m (loc (index m 2 (0,a)) A) = inside a A ⊗ₖ (1 : One (d^m)) := by
  rw [twoMap, AlgEquiv.trans_apply, cellMap_loc]
  exact (AlgEquiv.symm_apply_eq _).mpr (toCfg_kron_one _).symm

lemma twoMap_right (a : Fin m) (A : One d) :
    twoMap d m (loc (index m 2 (1,a)) A) = (1 : One (d^m)) ⊗ₖ inside a A := by
  rw [twoMap, AlgEquiv.trans_apply, cellMap_loc]
  exact (AlgEquiv.symm_apply_eq _).mpr (toCfg_one_kron _).symm

/-- Agreement in every representation of the local algebra, applied
on a ring of length L and one of length M. -/
structure LocalTerm (d m : ℕ) where
  op : ∀ (L : ℕ) [NeZero L], Fin L → ChainOp d L
  herm : ∀ (L : ℕ) [NeZero L], m ≤ L → ∀ i, (op L i)ᴴ = op L i
  natural : ∀ {L M : ℕ} [NeZero L] [NeZero M] {κ : Type} [Fintype κ] [DecidableEq κ]
      (f : ChainOp d L →ₐ[ℂ] Mat κ) (g : ChainOp d M →ₐ[ℂ] Mat κ)
      (i : Fin L) (j : Fin M), m ≤ L → m ≤ M → Agree f g i j m → f (op L i) = g (op M j)

variable [NeZero m] [NeZero L]

def insert (d m : ℕ) (hL : 4 ≤ L) (p : Fin L) :
    ChainOp d (m*2) →ₐ[ℂ] ChainOp (d^m) L :=
  (pair (next_ne hL p).symm).comp (twoMap d m).toAlgHom

lemma cell_agree (hL : 4 ≤ L) (p : Fin L) (a : Fin m) :
    Agree (cellMap d m L).toAlgHom (insert d m hL p) (index m L (p,a)) (index m 2 (0,a)) m := by
  intro k hk A
  by_cases ha : a.val + k < m
  · rw [advance p a k ha, advance 0 a k ha, AlgEquiv.toAlgHom_apply, cellMap_loc,
      insert, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, twoMap_left, pair_kron, loc_one, mul_one]
  · have hb := le_of_not_gt ha
    rw [advance_next p a k hb hk, advance_next 0 a k hb hk, zero_add,
      AlgEquiv.toAlgHom_apply, cellMap_loc, insert, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
      twoMap_right, pair_kron, loc_one, one_mul]

namespace LocalTerm

variable (X : LocalTerm d m)

def sum (X : LocalTerm d m) (L : ℕ) [NeZero L] : ChainOp d L :=
  ∑ i, X.op L i

/-- Add all terms starting in the first of two cells. -/
def bond : Two (d^m) :=
  twoMap d m (∑ a, X.op (m*2) (index m 2 (0,a)))

lemma bond_herm : X.bondᴴ = X.bond := by
  rw [bond, twoMap_star, conjTranspose_sum]
  simp only [X.herm _ (by omega : m ≤ m*2)]

lemma cell_sum (hL : 4 ≤ L) (p : Fin L) :
    cellMap d m L (∑ a, X.op (m*L) (index m L (p,a))) = link hL X.bond p := by
  rw [link,bond,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact X.natural _ _ _ _ (Nat.le_mul_of_pos_right _ (by omega)) (by omega)
    (cell_agree hL p a)

theorem grouped (hL : 4 ≤ L) :
    Matrix.reindex (pack d m L) (pack d m L) (X.sum (m*L)) = hamiltonian hL X.bond := by
  change cellMap d m L (X.sum (m*L)) = _
  rw [sum, ← Equiv.sum_comp (index m L) (X.op _), Fintype.sum_prod_type,
    map_sum, hamiltonian]
  exact Finset.sum_congr rfl fun p _ => X.cell_sum hL p

end LocalTerm
end Cells
end Kpz.Yangian
