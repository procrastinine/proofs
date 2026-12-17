import Kpz.Yangian.Place
import Kpz.YangianEnergy.Reshetikhin

/-!
# Embedding bonds and triples on a periodic chain

Tensor products of commuting site embeddings assign a local matrix
to any ordered list of distinct sites. For two consecutive sites of
an interval this agrees with the open-chain embedding.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian.Periodic

variable {d L : ℕ} {x y z w : Fin L}

section Pair

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Mat α →ₐ[ℂ] ChainOp d L) (B : Mat β →ₐ[ℂ] ChainOp d L)
    (hab : ∀ M N, Commute (A M) (B N))

def combine : PairM α β →ₐ[ℂ] ChainOp d L :=
  (Algebra.TensorProduct.lift A B hab).comp (Matrix.kroneckerAlgEquiv α β ℂ).symm.toAlgHom

lemma combine_kron (X : Mat α) (Y : Mat β) :
    combine A B hab (X ⊗ₖ Y) = A X * B Y := by
  simp only [combine, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, kroneckerAlgEquiv_symm_apply,
    kroneckerLinearEquiv_symm_kronecker, Algebra.TensorProduct.lift_tmul]

end Pair

def pair (hxy : x ≠ y) : Two d →ₐ[ℂ] ChainOp d L :=
  combine (locAlg x) (locAlg y) (fun A B => loc_comm hxy A B)

lemma pair_kron (hxy : x ≠ y) (A B : One d) : pair hxy (A ⊗ₖ B) = loc x A * loc y B :=
  combine_kron _ _ _ A B

lemma pair_place [NeZero d] (i : Fin L) (h : Two d) :
    pair (show i.castSucc ≠ i.succ by intro h; simpa using congrArg Fin.val h) h = place i h := by
  rw [sum_two h]
  simp only [map_sum, map_smul, pair_kron, place_kron]

lemma pair_star (hxy : x ≠ y) (h : Two d) : (pair hxy h)ᴴ = pair hxy hᴴ := by
  rw [sum_two h]
  simp only [map_sum, map_smul, pair_kron, conjTranspose_sum, conjTranspose_smul,
    conjTranspose_kronecker, conjTranspose_mul, conjTranspose_loc, loc_comm hxy.symm]

lemma commute_pair (hxy : x ≠ y) {M : ChainOp d L}
    (ha : ∀ A : One d, Commute M (loc x A)) (hb : ∀ B : One d, Commute M (loc y B))
    (h : Two d) : Commute M (pair hxy h) := by
  rw [sum_two h]
  simp only [map_sum, map_smul, pair_kron]
  refine Commute.sum_right _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
    Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ => ?_
  exact ((ha _).mul_right (hb _)).smul_right _

lemma loc_pair (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) (A : One d) (h : Two d) :
    Commute (loc z A) (pair hxy h) :=
  commute_pair hxy (loc_comm hzx A) (loc_comm hzy A) h

lemma pair_disjoint (hxy : x ≠ y) (hzw : z ≠ w)
    (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (M N : Two d) :
    Commute (pair hxy M) (pair hzw N) :=
  commute_pair hzw (fun A => (loc_pair hxy hxz.symm hyz.symm A M).symm)
    (fun A => (loc_pair hxy hxw.symm hyw.symm A M).symm) N

def triple (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    TripleM (Fin d) (Fin d) (Fin d) →ₐ[ℂ] ChainOp d L :=
  combine (locAlg x) (pair hyz) (loc_pair hyz hxy hxz)

lemma triple_kron (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (A : One d) (M : Two d) :
    triple hxy hxz hyz (A ⊗ₖ M) = loc x A * pair hyz M :=
  combine_kron (locAlg x) (pair hyz) (loc_pair hyz hxy hxz) A M

lemma triple_23 (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (M : Two d) :
    triple hxy hxz hyz (emb23 M) = pair hyz M := by
  have he : emb23 (ι := Fin d) M = (1 : One d) ⊗ₖ M := by
    ext ⟨i,j,k⟩ ⟨i',j',k'⟩
    simp only [emb23_apply, kronecker_apply, Matrix.one_apply]
  rw [he, triple_kron, loc_one, one_mul]

lemma triple_12 (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (M : Two d) :
    triple hxy hxz hyz (emb12 M) = pair hxy M := by
  have he (A B : One d) :
      emb12 (κ' := Fin d) (A ⊗ₖ B) = A ⊗ₖ (B ⊗ₖ (1 : One d)) := by
    ext ⟨i,j,k⟩ ⟨i',j',k'⟩
    simp only [emb12_apply, kronecker_apply, Matrix.one_apply, mul_assoc]
  rw [sum_two M, ← emb12Hom_apply]
  simp only [map_sum, map_smul, emb12Hom_apply, he, triple_kron, pair_kron,
    loc_one, mul_one]

theorem local_difference {h Y : Two d} (hr : Reshetikhin h Y)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    adM (pair hxy h + pair hyz h) (adM (pair hxy h) (pair hyz h)) =
      pair hyz Y - pair hxy Y := by
  have he := congrArg (triple (d := d) hxy hxz hyz) hr
  simpa only [ad_apply, map_add, map_mul, map_sub, triple_12, triple_23] using he

end Kpz.Yangian.Periodic
