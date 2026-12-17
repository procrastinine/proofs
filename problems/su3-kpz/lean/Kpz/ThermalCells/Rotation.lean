import Kpz.ThermalCells.Configuration

/-!
# Site permutations and translations of periodic interactions

Reindexing configurations by a site permutation transports the
on-site operator algebras. Translations preserve every periodic
Hamiltonian with a common bond.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian.Periodic

variable {d L : ℕ}

def permute (d : ℕ) (σ : Equiv.Perm (Fin L)) : Cfg d L ≃ Cfg d L :=
  Equiv.arrowCongr σ (Equiv.refl (Fin d))

lemma permute_apply (σ : Equiv.Perm (Fin L)) (x : Cfg d L) (i : Fin L) :
    permute d σ x (σ i) = x i := by
  change x (σ.symm (σ i)) = x i
  rw [Equiv.symm_apply_apply]

lemma permute_loc (σ : Equiv.Perm (Fin L)) (i : Fin L) (A : One d) :
    reindex (permute d σ) (permute d σ) (loc i A) = loc (σ i) A := by
  ext x y
  obtain ⟨x,rfl⟩ := (permute d σ).surjective x
  obtain ⟨y,rfl⟩ := (permute d σ).surjective y
  rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    loc_apply,loc_apply]
  refine if_congr ?_ (by rw [permute_apply,permute_apply]) rfl
  rw [Cells.update_iff, Cells.update_iff]
  constructor
  · intro h j
    obtain ⟨k,rfl⟩ := σ.surjective j
    intro hk
    rw [permute_apply,permute_apply,h k (fun e => hk (congrArg σ e))]
  · intro h k hk
    simpa only [permute_apply] using h (σ k) (σ.injective.ne hk)

lemma permute_pair (σ : Equiv.Perm (Fin L)) {i j : Fin L} (hij : i ≠ j) (h : Two d) :
    reindex (permute d σ) (permute d σ) (pair hij h) = pair (σ.injective.ne hij) h := by
  let F := reindexAlgEquiv ℂ ℂ (permute d σ)
  have hf (k : Fin L) (A : One d) : F (loc k A) = loc (σ k) A := permute_loc σ k A
  change F (pair hij h) = _
  rw [sum_two h]
  simp only [map_sum, map_smul, pair_kron, map_mul, hf]

variable [NeZero L]

def rotate (d : ℕ) (k : Fin L) : Cfg d L ≃ Cfg d L := permute d (Equiv.addRight k)

lemma rotate_loc (k i : Fin L) (A : One d) :
    reindex (rotate d k) (rotate d k) (loc i A) = loc (i+k) A :=
  permute_loc (Equiv.addRight k) i A

lemma rotate_link (hL : 4 ≤ L) (k i : Fin L) (h : Two d) :
    reindex (rotate d k) (rotate d k) (link hL h i) = link hL h (i+k) := by
  rw [rotate, link, permute_pair]
  exact (link_eq hL h (i:=i+k) (j:=i+1+k) (by abel)
    ((Equiv.addRight k).injective.ne (next_ne hL i).symm)).symm

theorem rotate_hamiltonian (hL : 4 ≤ L) (k : Fin L) (h : Two d) :
    reindex (rotate d k) (rotate d k) (hamiltonian hL h) = hamiltonian hL h := by
  change reindexAlgEquiv ℂ ℂ (rotate d k) (∑ i, link hL h i) = ∑ i, link hL h i
  rw [map_sum]
  exact Fintype.sum_equiv (Equiv.addRight k) _ _ fun i => rotate_link hL k i h

end Kpz.Yangian.Periodic
