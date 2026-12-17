import Kpz.ThermalCurrent.VertexInterpolate

/-!
# Interpolation of a finite set of bounded labels

Only the distances between points with unequal labels occur in
the recursive formula. In particular the number of points may
overcount distinct eigenvalues.
-/

noncomputable section
open Finset
namespace Kpz.ThermalCurrent.Sparse

namespace Interpolate

variable {B : ℝ} {L : ℕ} {J : Type*} {t : Finset J} {x y : J → ℝ}

def constant (c : ℝ) (k : ℕ) := if k = 0 then c else 0

theorem constant_value (c : ℝ) (L : ℕ) (x : ℝ) : value L (constant c) x = c := by
  simp [value,constant,ite_mul]

theorem constant_bound (hB : 0 ≤ B) {c : ℝ} (hc : |c| ≤ 1) (L : ℕ) :
    Controlled B L (constant c) := by
  constructor
  · intro k
    refine le_trans ?_ (gradeCost_one hB L)
    by_cases he : k = 0
    · simpa [constant,he] using hc
    · simp [constant,he]
  · intro k hk
    exact ite_eq_right (by omega)

theorem constant_fit (hB : 0 ≤ B) (hy : ∀ i, |y i| ≤ 1)
    (hc : ¬∃ i ∈ t, ∃ j ∈ t, y i ≠ y j) (L : ℕ) (x : J → ℝ) :
    ∃ p, Controlled B L p ∧ ∀ i ∈ t, value L p (x i) = y i := by
  rcases t.eq_empty_or_nonempty with rfl|⟨j,hj⟩
  · exact ⟨constant 0,constant_bound hB (by norm_num) _,by simp⟩
  refine ⟨constant (y j),constant_bound hB (hy j) L,fun i hi => ?_⟩
  rw [constant_value]
  exact by_contra fun h => hc ⟨j,hj,i,hi,h⟩

theorem combine_fit [DecidableEq J] {i j : J} {p q : ℕ → ℝ}
    (hp : Controlled B L p) (hq : Controlled B L q)
    (hp' : ∀ k ∈ t.erase i, value L p (x k) = y k)
    (hq' : ∀ k ∈ t.erase j, value L q (x k) = y k)
    (hd : 1/2 ≤ |x j - x i|) :
    ∀ k ∈ t, value (L+1) (combine (x i) (x j) p q) (x k) = y k := by
  intro k hk
  have hz : x j - x i ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by norm_num) hd)
  have ha : (x k - x i) * value L p (x k) = (x k - x i) * y k := by
    by_cases he : k = i
    · simp [he]
    · rw [hp' k (mem_erase.mpr ⟨he,hk⟩)]
  have hb : (x k - x j) * value L q (x k) = (x k - x j) * y k := by
    by_cases he : k = j
    · simp [he]
    · rw [hq' k (mem_erase.mpr ⟨he,hk⟩)]
  rw [combine_value hp hq,ha,hb,div_eq_iff hz]
  ring

theorem interpolate (hB : 0 ≤ B) (hx : ∀ i, |x i| ≤ B) (hy : ∀ i, |y i| ≤ 1)
    (hsep : ∀ ⦃i j⦄, y i ≠ y j → 1/2 ≤ |x i - x j|) (ht : t.card ≤ L) :
    ∃ p, Controlled B L p ∧ ∀ i ∈ t, value L p (x i) = y i := by
  classical
  induction L generalizing t with
  | zero =>
    have he : t = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)
    exact constant_fit hB hy (by simp [he]) 0 x
  | succ L ih =>
    by_cases hc : ∃ i ∈ t, ∃ j ∈ t, y i ≠ y j
    · obtain ⟨i,hi,j,hj,hne⟩ := hc
      have hs := hsep hne.symm
      obtain ⟨p,hp,hp'⟩ := ih (t:=t.erase i) (by rw [card_erase_of_mem hi]; omega)
      obtain ⟨q,hq,hq'⟩ := ih (t:=t.erase j) (by rw [card_erase_of_mem hj]; omega)
      exact ⟨_,combine_bound hp hq (hx i) (hx j) hs,combine_fit hp hq hp' hq' hs⟩
    · exact constant_fit hB hy hc _ x

end Interpolate
end Kpz.ThermalCurrent.Sparse
