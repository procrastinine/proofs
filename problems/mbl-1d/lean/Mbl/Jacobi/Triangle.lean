module

public import Mbl.Jacobi.Principal

/-!
# Triangular restriction of a commuting matrix

Keep entries below the diagonal in the rectangle of rows strictly
after x and columns strictly before y. Applying the Sylvester operator
only introduces boundary terms from the two exterior rows, the
diagonal, and its immediate neighbors.
-/

@[expose] public section
noncomputable section

namespace Mbl.Jacobi.Chain

variable {n : ℕ} {A : Chain n} {M r c H : ℝ} {x y i j : ℕ} {B : ℕ → ℕ → ℝ}

def triangle (B : ℕ → ℕ → ℝ) (x y i j : ℕ) :=
  if x < i ∧ j < y ∧ j < i then B i j else 0

/-- Bounds on the four boundaries used in the triangular restriction. -/
structure Boundary (A : Chain n) (B : ℕ → ℕ → ℝ) (x y : ℕ) (r : ℝ) : Prop where
  left : ∀ j, 1 ≤ j → j ≤ x → |B x j| ≤ r
  right : ∀ i, y ≤ i → i ≤ n → |B i y| ≤ r
  diag : ∀ i, x ≤ i → i ≤ y → |B i i| ≤ r
  edge : ∀ i, x ≤ i → i < y → |A.t i * B (i+1) i| ≤ 2*r

private lemma first_loss (h : A.Boundary B x y r) (hr : 0 ≤ r)
    (hi : x < i) (hj : 1 ≤ j) (hjy : j < y) (hji : j < i) :
    |triangle B x y (i-1) j - B (i-1) j| ≤ r := by
  rw [triangle]
  split
  · rw [sub_self, abs_zero]; exact hr
  · rw [zero_sub, abs_neg]
    by_cases he : i-1 = x
    · rw [he]
      exact h.left j hj (by omega)
    · rw [show i-1 = j by omega]
      exact h.diag j (by omega) hjy.le

private lemma second_loss (h : A.Boundary B x y r) (hr : 0 ≤ r)
    (hi : x < i) (hin : i ≤ n) (hjy : j < y) (hji : j < i) :
    |triangle B x y i (j+1) - B i (j+1)| ≤ r := by
  rw [triangle]
  split
  · rw [sub_self, abs_zero]; exact hr
  · rw [zero_sub, abs_neg]
    by_cases he : j+1 = y
    · rw [he]
      exact h.right i (by omega) hin
    · rw [show j+1 = i by omega]
      exact h.diag i hi.le (by omega)

private lemma below_diag (hM : Bounded A M) (h : A.Boundary B x y r) (hr : 0 ≤ r)
    (hi : x < i) (hin : i ≤ n) (hj : 1 ≤ j) (hjy : j < y) (hji : j < i)
    (hc : |A.commutator B i j| ≤ c) :
    |A.commutator (triangle B x y) i j| ≤ c + 4*M*r := by
  have hm := zero_le_one.trans hM.one
  have he : A.commutator (triangle B x y) i j = A.commutator B i j +
      A.t (i-1) * (triangle B x y (i-1) j - B (i-1) j) -
      A.t j * (triangle B x y i (j+1) - B i (j+1)) := by
    simp only [commutator, action]
    rw [show triangle B x y i j = B i j from ite_eq_left ⟨hi,hjy,hji⟩,
      show triangle B x y (i+1) j = B (i+1) j from ite_eq_left (by omega),
      show triangle B x y i (j-1) = B i (j-1) from ite_eq_left (by omega)]
    ring
  rw [he]
  refine (abs_sub ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul (hM.edge (i-1) (by omega)) (first_loss h hr hi hj hjy hji)
    (abs_nonneg _) hm
  have h2 := mul_le_mul (hM.edge j (by omega)) (second_loss h hr hi hin hjy hji)
    (abs_nonneg _) hm
  exact (add_le_add (add_le_add hc h1) h2).trans (by linarith [mul_nonneg hm hr])

private lemma on_diag (hM : Bounded A M) (h : A.Boundary B x y r)
    (hr : 0 ≤ r) (hc : 0 ≤ c) (hi : x < i) (hiy : i < y) :
    |A.commutator (triangle B x y) i i| ≤ c + 4*M*r := by
  have he : A.commutator (triangle B x y) i i = A.t i * B (i+1) i - A.t (i-1) * B i (i-1) := by
    simp only [commutator, action]
    rw [show triangle B x y (i-1) i = 0 from ite_eq_right (by omega),
      show triangle B x y i (i+1) = 0 from ite_eq_right (by omega),
      show triangle B x y (i+1) i = B (i+1) i from ite_eq_left (by omega),
      show triangle B x y i (i-1) = B i (i-1) from ite_eq_left (by omega)]
    ring
  have hh := h.edge (i-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hh
  rw [he]
  exact (abs_sub ..).trans ((add_le_add (h.edge _ hi.le hiy) hh).trans (by
    linarith [le_mul_of_one_le_left hr hM.one]))

lemma triangle_bound (hM : Bounded A M) (h : A.Boundary B x y r)
    (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hcomm : ∀ i j, x < i → i ≤ n → 1 ≤ j → j < y → j < i → |A.commutator B i j| ≤ c)
    (hi : x < i) (hin : i ≤ n) (hj : 1 ≤ j) (hjy : j < y) :
    |A.commutator (triangle B x y) i j| ≤ c + 4*M*r := by
  rcases lt_trichotomy j i with hji | rfl | hij
  · exact below_diag hM h hr hi hin hj hjy hji (hcomm _ _ hi hin hj hjy hji)
  · exact on_diag hM h hr hc hi hjy
  · have hz (u v : ℕ) (hu : u ≤ v) : triangle B x y u v = 0 :=
      ite_eq_right (by omega)
    have hm := zero_le_one.trans hM.one
    rw [commutator, action, action, hz i j hij.le, hz (i-1) j (by omega),
      hz (i+1) j hij, hz i (j-1) (by omega), hz i (j+1) (by omega)]
    simp only [mul_zero, add_zero, sub_zero, abs_zero]
    positivity

/-- Control the full strict lower triangle in the overlapping rectangle. -/
theorem recover_triangle (hM : Bounded A M) (h : A.Boundary B x y r)
    (hr : 0 ≤ r) (hc : 0 ≤ c) (hH : 0 ≤ H)
    (hgap : A.WindowGap (above n x) (below n y) H)
    (hcomm : ∀ i j, x < i → i ≤ n → 1 ≤ j → j < y → j < i → |A.commutator B i j| ≤ c)
    (hi : x < i) (hin : i ≤ n) (hj : 1 ≤ j) (hjy : j < y) (hji : j < i) :
    |B i j| ≤ H * n * (c + 4*M*r) := by
  have hm := zero_le_one.trans hM.one
  obtain ⟨a,rfl⟩ := exists_site (by omega : 1 ≤ i) hin
  obtain ⟨b,rfl⟩ := exists_site hj (hji.le.trans hin)
  rw [← show triangle B x y (site a) (site b) = B (site a) (site b) from ite_eq_left ⟨hi,hjy,hji⟩]
  refine window_sylvester hgap hH (by positivity) ?_ ?_ ?_
    (mem_above.mpr hi) (mem_below.mpr hjy)
  · intro i hi j
    exact ite_eq_right (fun h => hi (mem_above.mpr h.1))
  · intro j hj i
    exact ite_eq_right (fun h => hj (mem_below.mpr h.2.1))
  · intro i hi j hj
    exact triangle_bound hM h hr hc hcomm (mem_above.mp hi) (site_mem i).2
      (site_mem j).1 (mem_below.mp hj)

end Mbl.Jacobi.Chain
