import Kpz.Graded.EnergySites

/-!
# An ordered sum from adjacent transpositions

A row collects pairs ending at one site. When the right endpoint moves
by one step, conjugating by the last transposition transports every old
pair, and one new adjacent pair is added. The braid relation implies that
exchanging two neighbouring sites preserves all other rows. In the two
affected rows the transported terms cancel in the commutator.
-/

noncomputable section

open Finset

namespace Kpz.Graded

namespace BraidSum

variable {R : Type*} [Ring R] {n : ℕ} {H D : ℕ → R}

/-- Relations between the adjacent transpositions and the adjacent pair
operators on a chain with `n` bonds. -/
structure Relations (H D : ℕ → R) (n : ℕ) : Prop where
  sq : ∀ i, i < n → H i * H i = 1
  braid : ∀ i, i+1 < n → H i * H (i+1) * H i = H (i+1) * H i * H (i+1)
  next : ∀ i, i+1 < n → H i * D (i+1) * H i = H (i+1) * D i * H (i+1)
  far : ∀ i j, i < n → j < n → (i+1 < j ∨ j+1 < i) →
    Commute (H i) (H j) ∧ Commute (H i) (D j)

def row (H D : ℕ → R) : ℕ → R
  | 0 => 0
  | i+1 => H i * row H D i * H i + D i

def ordered (H D : ℕ → R) (n : ℕ) : R := ∑ i ∈ range (n+1), row H D i

variable (h : Relations H D n) {i j : ℕ}

include h in
lemma early (hi : i < j) (hj : j < n) : Commute (H j) (row H D i) := by
  induction i with
  | zero => exact Commute.zero_right _
  | succ i ih =>
    obtain ⟨ha,hb⟩ := h.far j i hj (by omega) (.inr hi)
    exact ((ha.mul_right (ih (by omega))).mul_right ha).add_right hb

private lemma neighbouring {A B X U V : R} (ha : A*A = 1) (hb : B*B = 1)
    (hbr : A*B*A = B*A*B) (hu : A*V*A = B*U*B) (hx : Commute B X) :
    Commute A (B*(A*X*A+U)*B+V) := by
  have hv : A*(B*U*B)*A = V := by
    rw [← hu,← mul_assoc,← mul_assoc,ha,one_mul,mul_assoc,ha,mul_one]
  have hw : A*(B*(A*X*A)*B)*A = B*(A*X*A)*B := by
    calc
      _ = A*B*A*X*(A*B*A) := by simp only [mul_assoc]
      _ = B*A*(B*X*B)*A*B := by rw [hbr]; simp only [mul_assoc]
      _ = _ := by rw [hx.eq,mul_assoc X,hb,mul_one]; simp only [mul_assoc]
  have he : A*(B*(A*X*A+U)*B+V)*A = B*(A*X*A+U)*B+V := by
    simp only [mul_add,add_mul,hw,hv,hu]
    abel
  have hh := congrArg (fun x => x*A) he
  show _ * _ = _ * _
  simpa only [mul_assoc,ha,mul_one] using hh

include h in
lemma late (hi : i ≤ n) (hj : j+1 < i) : Commute (H j) (row H D i) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases (show j+1 ≤ i by omega).eq_or_lt with he|he
    · subst i
      exact neighbouring (h.sq j (by omega)) (h.sq (j+1) (by omega))
        (h.braid j (by omega)) (h.next j (by omega)) (early h (lt_add_one j) (by omega))
    · obtain ⟨ha,hb⟩ := h.far j i (by omega) (by omega) (.inl he)
      exact ((ha.mul_right (ih (by omega) he)).mul_right ha).add_right hb

include h in
theorem commutator (hj : j < n) :
    H j * ordered H D n - ordered H D n * H j = H j * D j - D j * H j := by
  have hs : Commute (H j) (row H D j + H j * row H D j * H j) := by
    show _ * _ = _ * _
    rw [mul_add,add_mul,← mul_assoc,← mul_assoc,h.sq _ hj,one_mul,
      mul_assoc _ (H j) (H j),h.sq _ hj,mul_one,add_comm]
  have he (k : ℕ) (hk : j < k) (hn : k ≤ n) :
      H j * ordered H D k - ordered H D k * H j = H j * D j - D j * H j := by
    induction k with
    | zero => omega
    | succ k ih =>
      unfold ordered
      rw [sum_range_succ]
      rcases (show j ≤ k by omega).eq_or_lt with e|e
      · subst k
        have h₀ := Commute.sum_right (range j) (row H D) (H j) fun i hi =>
          early h (mem_range.mp hi) hj
        rw [sum_range_succ,show row H D (j+1) = H j * row H D j * H j + D j from rfl,← add_assoc,add_assoc _ (row H D j),
          mul_add,add_mul,(h₀.add_right hs).eq]
        abel
      · have hl := late h hn (show j+1 < k+1 by omega)
        rw [mul_add,add_mul,hl.eq,add_sub_add_right_eq_sub]
        exact ih e (by omega)
  exact he n hj le_rfl

theorem conserved {Q : R} (hf : ∀ i, i < n → Commute Q (H i) ∧ Commute Q (D i)) :
    Commute Q (ordered H D n) := by
  refine Commute.sum_right _ _ _ fun i hi => ?_
  have h := mem_range.mp hi
  clear hi
  induction i with
  | zero => exact Commute.zero_right _
  | succ i ih =>
    obtain ⟨ha,hb⟩ := hf i (by omega)
    exact ((ha.mul_right (ih (by omega))).mul_right ha).add_right hb

end BraidSum

end Kpz.Graded
