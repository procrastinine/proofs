import Kpz.Yangian.BoundaryEstimate
import Kpz.Yangian.Cut
import Kpz.Setting.Reflect

/-!
# Reflection and the other endpoint

Spatial reflection changes the sign of the ordered charge and flips
the two legs of a general interaction. In particular the estimate
at the left endpoint also tests leakage through the right endpoint.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.Setting Kpz.Rows Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian

variable {N d n : ℕ} {G : LieAlg N} (V : Rep G (Fin d))

lemma flip_total (A : One d) : flip (total A) = total A := by
  rw [total_apply, map_add, flip_kron, flip_kron, add_comm]

lemma flip_flip (X : Two d) : flip (flip X) = X := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rfl

variable [NeZero d]

lemma rv_toCfg (X : Two d) : rv (toCfg X) = toCfg (flip X) := by
  ext c c'
  rw [rv_apply, toCfg_apply, toCfg_apply]
  rfl

lemma rv_ad (A B : ChainOp d n) : rv (adM A B) = adM (rv A) (rv B) := by
  rw [ad_apply, rv_sub, rv_mul, rv_mul, ad_apply]

lemma rv_sites (x y : Fin n) : rv (sites V x y) = sites V x.rev y.rev := by
  simp only [sites, rv_sum, rv_mul, rv_loc]

lemma rv_ms (X : ChainOp d n) : ms (rv X) = ms X := by
  rw [ms, ← rv_conjTranspose, ← rv_mul, ntr, trace_rv]
  rfl

lemma sum_rev {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    ∑ i : Fin n, f i.rev = ∑ i, f i := Equiv.sum_comp Fin.revPerm f

private def orderedEntry (A : One d) (x y : Fin n) : ChainOp d n :=
  if x < y then adM (sites V x y) (loc x A) else 0

omit [NeZero d] in
private lemma ordered_double (A : One d) (n : ℕ) :
    ordered V A n = -Complex.I • ∑ y : Fin n, ∑ x, orderedEntry V A x y := by
  rw [ordered_eq_sites]
  apply congrArg (-Complex.I • ·)
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold orderedEntry
  rw [← Finset.sum_filter, show univ.filter (· < y) = Iio y by ext; simp]

private lemma entry_rev (v : Fin N → ℝ) (x y : Fin n) :
    rv (orderedEntry V (V.act v) x y) = -orderedEntry V (V.act v) y.rev x.rev := by
  simp only [orderedEntry, Fin.rev_lt_rev]
  split_ifs with hxy
  · have hn := (Fin.rev_lt_rev.mpr hxy).ne
    have he := ad_eq_zero (sites_comm_act V hn v).symm
    rw [map_add, add_comm] at he
    have hf : sites V x.rev y.rev = sites V y.rev x.rev := by
      unfold sites
      exact Finset.sum_congr rfl fun _ _ => loc_comm hn.symm _ _
    rw [rv_ad, rv_sites, rv_loc, hf]
    exact eq_neg_of_add_eq_zero_left he
  · rw [neg_zero]
    rfl

lemma rv_ordered (v : Fin N → ℝ) (n : ℕ) : rv (ordered V (V.act v) n) = -ordered V (V.act v) n := by
  rw [ordered_double, rv_smul]
  simp only [rv_sum, entry_rev, Finset.sum_neg_distrib, smul_neg]
  have he : (∑ y : Fin n, ∑ x : Fin n, orderedEntry V (V.act v) y.rev x.rev) =
      ∑ y : Fin n, ∑ x, orderedEntry V (V.act v) x y := by
    rw [Finset.sum_congr rfl (fun y _ => sum_rev (n := n)
      (fun x => orderedEntry V (V.act v) y.rev x))]
    rw [sum_rev (n := n) (fun x => ∑ y, orderedEntry V (V.act v) x y), Finset.sum_comm]
  rw [he]

variable (η : Bond d)

def reflected : Bond d := Bond.ofHerm (rv η.h) (by rw [← rv_conjTranspose, η.herm])

lemma rv_hamiltonian (n : ℕ) : rv (η.HZ 0 n) = (reflected η).HZ 0 n := by
  cases n with
  | zero =>
    simp only [Bond.HZ, Nat.cast_zero, add_zero, Ico_self, Finset.sum_empty]
    rfl
  | succ n =>
    rw [HZ_bonds, HZ_bonds, rv_sum, ← sum_rev
      (fun i : Fin n => (reflected η).bondF 0 (n+1) i.val)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h₀ : i.val + 2 ≤ n+1 := by omega
    have h₁ : i.rev.val + 2 ≤ n+1 := by omega
    rw [Bond.bondF, Bond.bondF, dite_eq_left (by omega), dite_eq_left (by omega),
      sub_zero, sub_zero, Int.toNat_natCast, Int.toNat_natCast, rv_padL h₀,
      show n+1-2-i.val = i.rev.val by rw [Fin.val_rev]; omega]
    rfl

lemma rv_response (v : Fin N → ℝ) (n : ℕ) :
    rv (response V η (V.act v) n) = -response V (reflected η) (V.act v) n := by
  rw [response, response, rv_smul, rv_ad, rv_hamiltonian, rv_ordered, map_neg, smul_neg]

lemma size_reflected (v : Fin N → ℝ) : size V (reflected η) (V.act v) = size V η (V.act v) := by
  funext n
  rw [size, size, ← rv_ms (response V η _ _), rv_response]
  simp only [ms, conjTranspose_neg, neg_mul, mul_neg, neg_neg]

end Kpz.Yangian
