import Kpz.YangianEnergy.Continuity
import Kpz.LaxFamily.ChargeConj

/-!
# Symmetry and adjoints of the periodic densities

Any on-site matrix which preserves a bond also preserves its copies on
the ring. Lie invariance in particular gives this for every word in
the exponentials of the spin operators.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : Two d}

lemma Invariant.tensor_group (hi : Invariant V h) (γ : FreeGroup (Fin N → ℝ)) :
    Commute h (V.grp γ ⊗ₖ V.grp γ) := by
  symm
  induction γ with
  | one => rw [map_one, one_kronecker_one]; exact Commute.one_left _
  | of θ =>
    rw [Rep.grp_of, ← expI_kron]
    exact Kpz.Singlet.commute_expI (hi.act θ).symm 1
  | inv_of θ hθ =>
    rw [Rep.grp_inv, ← conjTranspose_kronecker]
    refine comm_conjTranspose_of_unitary ?_ hθ
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, Rep.grp_unitary, one_kronecker_one]
  | mul x y hx hy =>
    rw [map_mul, mul_kronecker_mul]
    exact hx.mul_left hy

namespace Periodic

variable {L : ℕ} {x y : Fin L}

lemma pair_tp (hxy : x ≠ y) {U : One d} (hu : Commute h (U ⊗ₖ U)) :
    Commute (pair hxy h) (tp U) := by
  let s : Finset (Fin L) := {x,y}
  have he : pair hxy (U ⊗ₖ U) = tpS s U := by
    have hl := tpS_list U [x,y] (by simp [hxy])
    simpa [pair_kron, s] using hl
  rw [tp_eq_tpS_mul s, ← he]
  refine (hu.map (pair hxy)).mul_right ?_
  have hl := tpS_list U sᶜ.toList (Finset.nodup_toList _)
  rw [Finset.toList_toFinset] at hl
  rw [← hl]
  exact Commute.list_prod_right _ _ fun Z hZ => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hZ
    have hn : i ≠ x ∧ i ≠ y := by simpa [s] using hi
    exact (loc_pair hxy hn.1 hn.2 U h).symm

lemma pair_charge (hxy : x ≠ y) {q : One d} (hq : Commute h (total q)) :
    Commute (pair hxy h) (∑ i, loc i q) := by
  have hs : ∑ i : Fin L, loc i q =
      pair hxy (total q) + ∑ i ∈ ({x,y} : Finset (Fin L))ᶜ, loc i q := by
    rw [← Finset.sum_add_sum_compl {x,y}, total_apply, map_add, pair_kron, pair_kron,
      loc_one, loc_one, mul_one, one_mul, sum_insert (by simp [hxy]), sum_singleton]
  rw [hs]
  refine (hq.map (pair hxy)).add_right (Commute.sum_right _ _ _ fun i hi => ?_)
  have hn : i ≠ x ∧ i ≠ y := by simpa using hi
  exact (loc_pair hxy hn.1 hn.2 q h).symm

section Operators

variable [NeZero L] {ι : Type*} [Fintype ι] [DecidableEq ι] {A Y : Fin L → Mat ι}

lemma bracket_star (ha : ∀ i, (A i)ᴴ = A i) (i : Fin L) :
    (bracket A i)ᴴ = -bracket A i := by
  rw [bracket, ad_apply, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, ha, ha,
    neg_sub]

lemma current_star (ha : ∀ i, (A i)ᴴ = A i) (i : Fin L) :
    (current A i)ᴴ = current A i := by
  rw [current, conjTranspose_smul, bracket_star ha, Complex.star_def, Complex.conj_I,
    neg_smul, smul_neg, neg_neg]

lemma flux_star (ha : ∀ i, (A i)ᴴ = A i) (hy : ∀ i, (Y i)ᴴ = Y i) (i : Fin L) :
    (flux A Y i)ᴴ = flux A Y i := by
  rw [flux, ad_apply, conjTranspose_add, hy, conjTranspose_sub,
    conjTranspose_mul, conjTranspose_mul, bracket_star ha, ha, neg_mul, mul_neg, neg_sub_neg]

lemma current_comm {M : Mat ι} (hc : ∀ i, Commute (A i) M) (i : Fin L) :
    Commute (current A i) M := by
  rw [current, bracket, ad_apply]
  exact (((hc _).mul_left (hc _)).sub_left ((hc _).mul_left (hc _))).smul_left _

lemma flux_comm {M : Mat ι} (hc : ∀ i, Commute (A i) M)
    (hy : ∀ i, Commute (Y i) M) (i : Fin L) : Commute (flux A Y i) M := by
  have hb : Commute (bracket A i) M :=
    ((hc _).mul_left (hc _)).sub_left ((hc _).mul_left (hc _))
  exact (hy i).add_left (((hc _).mul_left hb).sub_left (hb.mul_left (hc _)))

end Operators

end Periodic

end Kpz.Yangian
