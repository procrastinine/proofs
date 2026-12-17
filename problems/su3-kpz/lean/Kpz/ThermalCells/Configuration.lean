import Kpz.ThermalCells.Naturality

/-!
# Consecutive cells on a ring

Our equivalence turns m successive sites into one site of
dimension d^m. The index identities also apply at the periodic seam.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast
open scoped Kronecker Matrix.Norms.Operator ContDiff

namespace Kpz.Yangian

open Periodic

namespace Cells

variable {d m L M N : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

def index (m L : ℕ) : Fin L × Fin m ≃ Fin (m*L) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm L m))

theorem index_val (p : Fin L) (a : Fin m) :
    (index m L (p,a)).val = a.val + m*p.val := by
  simp only [index, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]

def pack (d m L : ℕ) : Cfg d (m*L) ≃ Cfg (d^m) L :=
  ((Equiv.arrowCongr (index m L).symm (Equiv.refl (Fin d))).trans
    (Equiv.curry (Fin L) (Fin m) (Fin d))).trans
      (Equiv.piCongrRight fun _ => finFunctionFinEquiv)

def chunk (x : Cfg d (m*L)) (p : Fin L) : Cfg d m := fun a => x (index m L (p,a))

theorem pack_apply (x : Cfg d (m*L)) (p : Fin L) :
    pack d m L x p = finFunctionFinEquiv (chunk x p) := rfl

theorem update_iff (x y : Cfg d L) (p : Fin L) :
    y = Function.update x p (y p) ↔ ∀ k, k ≠ p → y k = x k := by
  constructor
  · intro h k hk
    exact (congrFun h k).trans (Function.update_of_ne hk _ _)
  · intro h
    funext k
    by_cases hk : k = p
    · subst k; rw [Function.update_self]
    rw [Function.update_of_ne hk, h k hk]

theorem match_iff (x y : Cfg d (m*L)) (p : Fin L) (a : Fin m) :
    (y = Function.update x (index m L (p,a)) (y (index m L (p,a)))) ↔
      pack d m L y = Function.update (pack d m L x) p (pack d m L y p) ∧
      chunk y p = Function.update (chunk x p) a (chunk y p a) := by
  simp only [update_iff]
  simp only [pack_apply, Equiv.apply_eq_iff_eq]
  constructor
  · intro h
    constructor
    · intro k hk
      funext t
      exact h _ (fun he => hk (congrArg Prod.fst ((index m L).injective he)))
    · intro t ht
      exact h _ (fun he => ht (congrArg Prod.snd ((index m L).injective he)))
  · rintro ⟨h₁,h₂⟩ k
    obtain ⟨⟨r,t⟩,rfl⟩ := (index m L).surjective k
    intro hk
    by_cases hr : r = p
    · subst r
      exact h₂ t (fun ht => hk (ht ▸ rfl))
    exact congrFun (h₁ r hr) t

def inside (a : Fin m) (A : One d) : One (d^m) :=
  Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv (loc a A)

def cellMap (d m L : ℕ) : ChainOp d (m*L) ≃ₐ[ℂ] ChainOp (d^m) L :=
  Matrix.reindexAlgEquiv ℂ ℂ (pack d m L)

lemma cellMap_loc (p : Fin L) (a : Fin m) (A : One d) :
    cellMap d m L (loc (index m L (p,a)) A) = loc p (inside a A) := by
  ext x y
  obtain ⟨x,rfl⟩ := (pack d m L).surjective x
  obtain ⟨y,rfl⟩ := (pack d m L).surjective y
  rw [cellMap, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, loc_apply, loc_apply]
  have he : inside a A (pack d m L x p) (pack d m L y p) =
      loc a A (chunk x p) (chunk y p) := by
    rw [inside, Matrix.reindex_apply, Matrix.submatrix_apply, pack_apply, pack_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [he, loc_apply, ← ite_and]
  exact if_congr (match_iff x y p a) rfl rfl

variable [NeZero m] [NeZero L]

lemma index_nat (p : Fin L) (a : Fin m) :
    index m L (p,a) = ((a.val + m*p.val : ℕ) : Fin (m*L)) := by
  rw [← index_val, Fin.cast_val_eq_self]

lemma next (p : Fin L) :
    (((m * (p+1).val : ℕ) : Fin (m*L))) = ((m*p.val + m : ℕ) : Fin (m*L)) := by
  have hp : (p+1).val = (p.val+1) % L := by
    rw [← Fin.val_natCast, Nat.cast_add, Fin.cast_val_eq_self, Nat.cast_one]
  apply Fin.ext
  rw [Fin.val_natCast, Fin.val_natCast, hp, ← Nat.mul_mod_mul_left, Nat.mod_mod,
    Nat.mul_add, Nat.mul_one]

lemma advance (p : Fin L) (a : Fin m) (k : ℕ) (h : a.val + k < m) :
    index m L (p,a) + k = index m L (p,⟨a.val+k,h⟩) := by
  rw [index_nat, index_nat, ← Nat.cast_add]
  congr 1
  dsimp
  omega

lemma advance_next (p : Fin L) (a : Fin m) (k : ℕ) (h : m ≤ a.val + k) (hk : k < m) :
    index m L (p,a) + k =
      index m L (p+1,⟨a.val+k-m,by omega⟩) := by
  rw [index_nat, index_nat, Nat.cast_add _ (m*(p+1).val), next, ← Nat.cast_add, ← Nat.cast_add]
  congr 1
  dsimp
  omega

end Cells
end Kpz.Yangian
