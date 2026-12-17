import Kpz.Yangian.WordReduction

/-!
# The commutant of the oriented pairs

Let C be the commutant of the oriented pairs Q and P the trace
projection onto C. Invariance of C under the simultaneous spins Δ
implies that Δ − PΔ commutes with C, whereas PΔ belongs to C.
Any central element of C therefore commutes with Δ and is scalar.
Consequently P evaluates to the normalized trace on the commutant
of C. This avoids classifying finite-dimensional matrix algebras.

The identity ∑ ΔₐQₐ = 0 will separate out the projections PΔₐ.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} (V : Rep G (Fin d))

lemma oriented_star (a : Fin N) :
    (oriented V (V.T a))ᴴ = -oriented V (V.T a) := by
  rw [oriented_apply, ad_apply, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_kronecker, conjTranspose_one, V.herm, coupling_herm, neg_sub]

theorem spin_pair_zero : ∑ a, total (V.T a) * oriented V (V.T a) = 0 := by
  obtain ⟨z,hz⟩ := site_casimir V
  have he : ∑ a, total (V.T a) * (V.T a ⊗ₖ (1 : One d)) = z • 1 + coupling V := by
    simp only [total_apply, add_mul, ← mul_kronecker_mul, one_mul, mul_one,
      Finset.sum_add_distrib]
    rw [← sum_kron, hz, smul_kronecker, one_kronecker_one, coupling]
  have hf := congrArg (adM (coupling V)) he
  have hg (a : Fin N) : adM (coupling V) (total (V.T a)) = 0 :=
    ad_eq_zero (coupling_invariant V a)
  simp only [map_sum, ad_mul, hg, zero_mul, zero_add, map_add, map_smul, ← oriented_apply] at hf
  rw [hf]
  simp [ad_apply]

def pairComm : Submodule ℂ (Two d) where
  carrier := {M | ∀ a, M * oriented V (V.T a) = oriented V (V.T a) * M}
  zero_mem' a := by rw [zero_mul, mul_zero]
  add_mem' := fun {M L} hm hl a => by rw [add_mul, mul_add, hm a, hl a]
  smul_mem' := fun z M hm a => by rw [smul_mul_assoc, mul_smul_comm, hm a]

lemma pairComm_one : (1 : Two d) ∈ pairComm V := fun _ => by rw [one_mul, mul_one]

lemma pairComm_star : SelfAdjointSpace (pairComm V) := by
  intro M hm a
  have he := congrArg Matrix.conjTranspose (hm a)
  rw [conjTranspose_mul, conjTranspose_mul, oriented_star, neg_mul, mul_neg, neg_inj] at he
  exact he.symm

variable {V} {M L : Two d}

lemma pairComm_mul (hm : M ∈ pairComm V) (hl : L ∈ pairComm V) : M * L ∈ pairComm V := by
  intro a
  rw [mul_assoc, hl a, ← mul_assoc, hm a, mul_assoc]

lemma pairComm_ad (hm : M ∈ pairComm V) (a : Fin N) :
    adM (total (V.T a)) M ∈ pairComm V := by
  intro b
  rw [← sub_eq_zero, ← ad_apply, ad_bracket, ad_eq_zero (hm b), map_zero,
    ad_oriented, ad_apply (V.T a), V.comm, map_smul, map_smul, map_sum, map_sum]
  simp only [map_smul, fun c => ad_eq_zero (hm c), smul_zero, Finset.sum_const_zero, sub_zero]

/-- An operator in the double commutant. -/
def DoubleComm (V : Rep G (Fin d)) (X : Two d) : Prop :=
  ∀ M ∈ pairComm V, X * M = M * X

lemma DoubleComm.pair (V : Rep G (Fin d)) (a : Fin N) :
    DoubleComm V (oriented V (V.T a)) := fun _ hm => (hm a).symm

lemma DoubleComm.mul (hm : DoubleComm V M) (hl : DoubleComm V L) :
    DoubleComm V (M * L) := fun X hx => by
  rw [mul_assoc, hl X hx, ← mul_assoc, hm X hx, mul_assoc]

lemma DoubleComm.sum {α : Type*} (s : Finset α) (f : α → Two d)
    (hf : ∀ a, DoubleComm V (f a)) : DoubleComm V (∑ a ∈ s, f a) := by
  intro M hm
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => hf a M hm

variable {P : Module.End ℂ (Two d)} (hp : TraceProjection (pairComm V) P)
include hp

lemma TraceProjection.pair_left (hm : M ∈ pairComm V) (X : Two d) :
    P (M * X) = M * P X :=
  hp.left (pairComm_star V) (fun _ => pairComm_mul hm) (fun _ h => pairComm_mul h hm) _

lemma TraceProjection.pair_right (hm : M ∈ pairComm V) (X : Two d) :
    P (X * M) = P X * M :=
  hp.right (pairComm_star V) (fun _ => pairComm_mul hm) (fun _ h => pairComm_mul h hm) _

lemma TraceProjection.outer (a : Fin N) :
    DoubleComm V (total (V.T a) - P (total (V.T a))) := by
  intro M hm
  have he := hp.fix (pairComm_star V) (pairComm_ad hm a)
  rw [ad_apply, map_sub, hp.pair_right hm, hp.pair_left hm] at he
  rw [sub_mul, mul_sub]
  linear_combination (norm := abel) -he

lemma TraceProjection.scalar (hd : DoubleComm V M) :
    ∃ z : ℂ, P M = z • 1 := by
  have hc (X : Two d) (hx : X ∈ pairComm V) : P M * X = X * P M := by
    rw [← hp.pair_right hx, ← hp.pair_left hx, hd X hx]
  have hi : Invariant V (P M) := by
    intro a
    have h := hp.outer a _ (hp.mem M)
    rw [sub_mul, mul_sub, hc _ (hp.mem _)] at h
    exact (sub_left_inj.mp h).symm
  exact hi.scalar_of_comm_oriented (fun a => ad_eq_zero (hp.mem M a))

lemma TraceProjection.ntr [NeZero d] (hd : DoubleComm V M) :
    P M = Kpz.LaxFamily.ntr M • 1 := by
  obtain ⟨z,hz⟩ := hp.scalar hd
  have he : Kpz.LaxFamily.ntr (P M) = Kpz.LaxFamily.ntr M := by
    have h := hp.pair M _ (pairComm_one V)
    rw [mul_one, mul_one] at h
    simp only [Kpz.LaxFamily.ntr, h]
  rw [hz, ntr_smul, ntr_one, mul_one] at he
  rw [hz, he]

end Kpz.Yangian
