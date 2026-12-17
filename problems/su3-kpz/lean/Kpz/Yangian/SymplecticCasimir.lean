import Kpz.Yangian.ClassicalSelection

/-!
# The quadratic Casimir of a two-column weight

For the symplectic root convention eᵢ² = 1/2, the row square is
three times the shorter-column indicator plus the longer-column
indicator. Summing the two arithmetic progressions gives the
separated Casimir in the coordinates u,v.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian.Columns

variable {n u v a b : ℕ} {δ : ℝ}

def rho (n : ℕ) (δ : ℝ) : Fin n → ℝ := fun i => δ * ((n : ℝ) - i.val)

lemma box_weight (c : ℝ) (ha : a ≤ n) :
    ∑ t ∈ Finset.range n, ((box a t : ℝ) * (c + 2 * ((n : ℝ) - t))) =
      (a : ℝ) * (c + 2*n - a + 1) := by
  rw [← Finset.sum_subset (Finset.range_mono ha)
    (f := fun t => (box a t : ℝ) * (c + 2 * ((n : ℝ) - t))) ?_]
  · have he (t : ℕ) (ht : t ∈ Finset.range a) : (box a t : ℝ) = 1 := by
      simp [box, Finset.mem_range.mp ht]
    rw [Finset.sum_congr (s₁ := Finset.range a) rfl
      (f := fun t => (box a t : ℝ) * (c + 2 * ((n : ℝ) - t)))
      (g := fun t : ℕ => c + 2*((n : ℝ)-t))
      (fun t ht => by rw [he t ht,one_mul])]
    clear he
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Finset.sum_range_succ, ih (by omega), Nat.cast_add, Nat.cast_one]
      ring
  intro t _ ht
  simp [box, mt Finset.mem_range.mpr ht]

lemma row_square (u v t : ℕ) :
    (row u v t : ℝ)^2 = 3 * (box (u-v) t : ℝ) + (box (u+v) t : ℝ) := by
  unfold row box
  split_ifs <;> first | omega | norm_num

theorem casimir (hd : δ^2 = 1/2) (hv : v ≤ u) (hn : u+v ≤ n) :
    weight n δ u v ⬝ᵥ weight n δ u v + 2 * (rho n δ ⬝ᵥ weight n δ u v) =
      (u : ℝ) * (2*n+3-u) - v * ((v : ℝ)+1) := by
  have he (t : Fin n) :
      weight n δ u v t * weight n δ u v t + 2 * (rho n δ t * weight n δ u v t) =
        (1/2 : ℝ) * ((box (u-v) t : ℝ) * (3 + 2 * ((n : ℝ) - t.val))
        + (box (u+v) t : ℝ) * (1 + 2 * ((n : ℝ) - t.val))) := by
    rw [weight, rho]
    calc
      _ = δ^2 * ((row u v t : ℝ)^2 + 2 * ((n : ℝ)-t.val) * (row u v t : ℝ)) := by ring
      _ = _ := by rw [hd, row_square, row, Nat.cast_add]; ring
  rw [dotProduct, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [he, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hsum (a : ℕ) (ha : a ≤ n) (c : ℝ) :
      ∑ t : Fin n, ((box a t : ℝ) * (c + 2 * ((n : ℝ) - t.val))) =
        (a : ℝ) * (c + 2*n - a + 1) := by
    simpa only [← Fin.sum_univ_eq_sum_range] using box_weight c ha
  rw [hsum _ (by omega), hsum _ hn, Nat.cast_sub hv, Nat.cast_add]
  ring

end Kpz.Yangian.Columns
