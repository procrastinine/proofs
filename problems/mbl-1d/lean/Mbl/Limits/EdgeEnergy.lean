module

public import Mbl.Limits.EdgeMotion

/-!
# Conservation of the squared edge amplitudes

The derivative of the partial sum of squares is a current through its
right endpoint. At the free boundary this current vanishes. Consequently
the bounds on any fixed set of amplitudes are independent of chain length.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open Filter MeasureTheory Finset Mbl.Memory Mbl.Memory.Ising Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace Edge

lemma variation {f f' : ℝ → ℝ} {c : ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hb : ∀ t, |f' t| ≤ c) (t : ℝ) : |f t - f 0| ≤ c * |t| := by
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := f')
      (fun t _ => (hf t).hasDerivWithinAt)
      (fun t _ => by simpa only [Real.norm_eq_abs] using hb t)
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ 0) (Set.mem_univ t)

namespace Motion

variable {n m : ℕ} {h J : ℕ → ℝ} (p : Motion h J n)

lemma continuous_a (j : ℕ) : Continuous (p.a j) := by
  rcases lt_or_ge j n with hj | hj
  · exact continuous_iff_continuousAt.mpr fun t => (p.da j hj t).continuousAt
  · rw [show p.a j = fun _ => 0 from funext (p.a_stop j hj)]
    exact continuous_const

lemma continuous_b (j : ℕ) : Continuous (p.b j) := by
  rcases lt_or_ge j n with hj | hj
  · exact continuous_iff_continuousAt.mpr fun t => (p.db j hj t).continuousAt
  · rw [show p.b j = fun _ => 0 from funext (p.b_stop j hj)]
    exact continuous_const

/-- Squared amplitude up to the first omitted site. -/
def energy (m : ℕ) (t : ℝ) : ℝ := ∑ j ∈ range m, (p.a j t ^ 2 + p.b j t ^ 2)

/-- Only the right boundary contributes to the change of energy. -/
theorem energy_D (hm : m ≤ n) (t : ℝ) :
    HasDerivAt (p.energy m) (4 * prev J m * p.a m t * p.b (m-1) t) t := by
  induction m with
  | zero =>
    rw [show p.energy 0 = fun _ => 0 by funext s; simp [energy]]
    simpa [prev] using hasDerivAt_const t (0 : ℝ)
  | succ m ih =>
    have hd := (ih (by omega)).add
      (((p.da m (by omega) t).pow 2).add ((p.db m (by omega) t).pow 2))
    rw [show p.energy (m+1) = fun s => p.energy m s + (p.a m s ^ 2 + p.b m s ^ 2) by
      funext s
      simp [energy, sum_range_succ]]
    convert hd using 1
    rw [show prev J (m+1) = J m by simp [prev]]
    simp only [Nat.add_sub_cancel, Nat.reduceSub, Nat.cast_ofNat, pow_one]
    ring

/-- The energy is constant in a finite open chain. -/
theorem energy_eq (t : ℝ) : p.energy n t = p.energy n 0 := by
  have hd (s : ℝ) : HasDerivAt (p.energy n) 0 s := by
    simpa [p.a_stop n le_rfl] using p.energy_D le_rfl s
  have ht := variation (f' := fun _ => 0) (c := 0) hd (by simp) t
  simpa [sub_eq_zero] using ht

lemma energy_le (t : ℝ) : p.energy n t ≤ 1 := by
  rw [p.energy_eq, energy]
  have he : (∑ j ∈ range n, (p.a j 0 ^ 2 + p.b j 0 ^ 2)) =
      ∑ j ∈ range n, if j = 0 then (1 : ℝ) else 0 := by
    refine sum_congr rfl fun j hj => ?_
    rw [p.a_zero j (mem_range.mp hj), p.b_zero j (mem_range.mp hj)]
    split <;> norm_num
  rw [he]
  simp only [sum_ite_eq', mem_range]
  split <;> norm_num

lemma square_le (j : ℕ) (t : ℝ) : p.a j t ^ 2 + p.b j t ^ 2 ≤ 1 := by
  rcases lt_or_ge j n with hj | hj
  · exact (single_le_sum (f := fun i => p.a i t ^ 2 + p.b i t ^ 2)
      (fun i _ => by positivity) (mem_range.mpr hj)).trans (p.energy_le t)
  · simp [p.a_stop j hj, p.b_stop j hj]

lemma a_bound (j : ℕ) (t : ℝ) : |p.a j t| ≤ 1 :=
  (sq_le_one_iff_abs_le_one _).mp
    ((le_add_of_nonneg_right (sq_nonneg _)).trans (p.square_le j t))

lemma b_bound (j : ℕ) (t : ℝ) : |p.b j t| ≤ 1 :=
  (sq_le_one_iff_abs_le_one _).mp
    ((le_add_of_nonneg_left (sq_nonneg _)).trans (p.square_le j t))

lemma a_square (hm : m ≤ n) (t : ℝ) : ∑ j ∈ range m, p.a j t ^ 2 ≤ 1 := by
  refine le_trans ?_ (p.energy_le t)
  unfold energy
  exact (sum_le_sum fun j _ => le_add_of_nonneg_right (sq_nonneg (p.b j t))).trans
    (sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun i _ _ => by positivity))

end Motion

end Edge

end Mbl.Limits
