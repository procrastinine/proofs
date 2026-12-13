module

public import Quench.Fields.WardStencil

/-!
# Reduction to the second-order equation

There are two allowed starting powers in the charged channel.
None of their nonnegative integer translates can be a root of the
extra fourth-order factor. The second-order equation has a unique
series at each such power once the first coefficient has been fixed.
-/

@[expose] public section
noncomputable section
namespace Quench.Virasoro.SpinEquation

def allowed (x : ℂ) := x = -1/15 ∨ x = 8/15

def row (a : ℕ → ℂ) (k j : ℕ) : ℂ := if j ≤ k then a (k - j) else 0

def solves (op : ℂ → (ℕ → ℂ) → ℂ) (x : ℂ) (a : ℕ → ℂ) :=
  ∀ k : ℕ, op (x+k) (row a k) = 0

theorem nonresonance {x : ℂ} (hx : allowed x) (k : ℕ) : extra (x+k) ≠ 0 := by
  rcases hx with rfl | rfl
  · by_cases hk : k ≤ 3
    · interval_cases k <;> norm_num [extra]
    have h : (4:ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
    have hn : (15*(-1/15+(k:ℝ))-43)*(15*(-1/15+(k:ℝ))-19)*
        (15*(-1/15+(k:ℝ))-4)*(15*(-1/15+(k:ℝ))+2)/50625 > 0 := by
      repeat' first | apply div_pos | apply mul_pos
      all_goals linarith
    unfold extra
    have nz := Complex.ofReal_ne_zero.mpr hn.ne'
    push_cast at nz
    exact nz
  · by_cases hk : k ≤ 3
    · interval_cases k <;> norm_num [extra]
    have h : (4:ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
    have hn : (15*(8/15+(k:ℝ))-43)*(15*(8/15+(k:ℝ))-19)*
        (15*(8/15+(k:ℝ))-4)*(15*(8/15+(k:ℝ))+2)/50625 > 0 := by
      repeat' first | apply div_pos | apply mul_pos
      all_goals linarith
    unfold extra
    have nz := Complex.ofReal_ne_zero.mpr hn.ne'
    push_cast at nz
    exact nz

theorem earlier {x : ℂ} {a : ℕ → ℂ} {k : ℕ}
    (ih : ∀ l, l < k → second (x+l) (row a l) = 0)
    (j : ℕ) (hj : 0 < j) : rem (x+k) (row a k) j = 0 := by
  unfold rem
  by_cases h : j ≤ k
  · have eq : (fun i => row a k (j+i)) = row a (k-j) := by
      funext i
      unfold row
      split <;> split
      · congr 1; omega
      all_goals first | rfl | omega
    rw [eq, show x + k - j = x + (↑(k-j):ℂ) by rw [Nat.cast_sub h]; ring]
    exact ih _ (by omega)
  · have hz (i : ℕ) : row a k (j+i) = 0 := ite_eq_right (by omega)
    have h0 : row a k j = 0 := ite_eq_right h
    simp only [second, h0, hz, mul_zero, add_zero]

theorem order_two_iff {x : ℂ} (hx : allowed x) (a : ℕ → ℂ) :
    solves sixth x a ↔ solves second x a := by
  constructor
  · intro h k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have rowk := h k
      rw [factor, fourth, earlier ih 1 (by decide), earlier ih 2 (by decide),
        earlier ih 3 (by decide), earlier ih 4 (by decide)] at rowk
      simp only [mul_zero, add_zero, sub_zero] at rowk
      simpa [rem] using (mul_eq_zero.mp rowk).resolve_left (nonresonance hx k)
  · intro h k
    have ih (l : ℕ) (_ : l < k) := h l
    rw [factor, fourth, earlier ih 1 (by decide), earlier ih 2 (by decide),
      earlier ih 3 (by decide), earlier ih 4 (by decide)]
    simp [rem, h k]

theorem leading_ne {x : ℂ} (hx : allowed x) {k : ℕ} (hk : 0 < k) :
    (x+k+1/15)*(x+k-8/15) ≠ 0 := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  rcases hx with rfl | rfl
  · have ht : 0 < (-1/15+(k:ℝ)+1/15)*(-1/15+(k:ℝ)-8/15) :=
      mul_pos (by linarith) (by linarith)
    have nz := Complex.ofReal_ne_zero.mpr ht.ne'
    push_cast at nz
    exact nz
  · have ht : 0 < (8/15+(k:ℝ)+1/15)*(8/15+(k:ℝ)-8/15) :=
      mul_pos (by linarith) (by linarith)
    have nz := Complex.ofReal_ne_zero.mpr ht.ne'
    push_cast at nz
    exact nz

theorem coefficient_uniqueness {x : ℂ} (hx : allowed x)
    {a b : ℕ → ℂ} (ha : solves sixth x a) (hb : solves second x b)
    (h : a 0 = b 0) : a = b := by
  have ha' := (order_two_iff hx a).mp ha
  funext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k = 0
    · exact hk.symm ▸ h
    have eq (j : ℕ) (hj : 0 < j) : row a k j = row b k j := by
      unfold row
      split
      · exact ih _ (by omega)
      · rfl
    have eq' : second (x+k) (row a k) = second (x+k) (row b k) :=
      (ha' k).trans (hb k).symm
    simp only [second, eq 1 (by decide), eq 2 (by decide), add_left_inj] at eq'
    simpa [row] using mul_left_cancel₀ (leading_ne hx (Nat.pos_of_ne_zero hk)) eq'

end Quench.Virasoro.SpinEquation
