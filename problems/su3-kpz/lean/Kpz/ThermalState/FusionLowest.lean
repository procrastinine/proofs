import Kpz.ThermalState.FusionSequence

/-!
# Reduction of the strip inequality to the least weighted mass
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


/-- Only the leading term of the probability at large widths is needed. -/
def TailControl (p : Field d) : Prop :=
  ∀ᶠ n in atTop, ∀ a : Jet.Plane d, ∀ u,
    (amplitude a - 1/16)*inverseSquare n ≤ p (a,n) u ∧
    p (a,n) u ≤ (amplitude a + 1/16)*inverseSquare n

lemma mass_coefficients {x A t z : ℝ} (ha : 1 ≤ A) (ht : 0 < t)
    (hc : (A+1/16)*t ≤ 1/4) (hz : 0 ≤ z)
    (hm : (1-(A+1/16)*t)*(A*x) + (A-1/16)*t*((2*A-2)*z) ≤ 2*(A*z)) :
    x ≤ (2+3*t)*z := by
  have hp : 0 < 1 - (A+1/16)*t := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hc
    (show 0 ≤ A*t*z from mul_nonneg (mul_nonneg (by linarith) ht.le) hz)
  apply le_of_mul_le_mul_left _ (mul_pos hp (show 0 < A by linarith))
  linarith only [hm,h₁,mul_nonneg ht.le hz]

def Lowest (w : Field d) (z : ℕ → ℝ) : Prop :=
  ∀ n, (∃ a : Jet.Plane d, mass w (a,n) = amplitude a * z n) ∧
    ∀ a : Jet.Plane d, amplitude a * z n ≤ mass w (a,n)

lemma exists_lowest (a₀ : Jet.Plane d) (w : Field d) : ∃ z, Lowest w z := by
  choose a _ ha using fun n : ℕ =>
    Finset.univ.exists_min_image (fun b => mass w (b,n) / amplitude b)
      ⟨a₀,Finset.mem_univ _⟩
  have hp (b : Jet.Plane d) : 0 < amplitude b := zero_lt_one.trans_le (amplitude_one _)
  refine ⟨fun n => mass w (a n,n) / amplitude (a n),fun n => ⟨⟨a n,?_⟩,fun b => ?_⟩⟩
  · exact (mul_div_cancel₀ _ (hp _).ne').symm
  · rw [mul_comm]
    exact (le_div_iff₀ (hp b)).mp (ha n b (Finset.mem_univ _))

variable {w : Field d} {z : ℕ → ℝ}

lemma Lowest.horizontal_bound (h : Lowest w z) (a : Jet.Plane d) (n : ℕ) :
    amplitude a * (z n + z (n+2)) ≤ ∑ j ∈ H (a,n+1), mass w j := by
  simp only [H,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
  rw [Finset.sum_insert (by simp; omega), Finset.sum_singleton,mul_add,add_comm]
  exact add_le_add ((h _).2 a) ((h _).2 a)

lemma Lowest.vertical_bound (h : Lowest w z) (a : Jet.Plane d) (n : ℕ) :
    (2*amplitude a - 2)*z n ≤ ∑ j ∈ V (a,n), mass w j := by
  rw [← vertical_height (a,n),Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hj
  exact (h _).2 b

lemma Lowest.positive (h : Lowest w z) (hw : ∀ i, 0 < mass w i) (n : ℕ) :
    0 < z n := by
  obtain ⟨a,ha⟩ := (h n).1
  apply pos_of_mul_pos_right (ha ▸ hw (a,n)) (zero_le_one.trans (amplitude_one a))

lemma Lowest.recurrence {F : Family d} {p b : Field d}
    (h : OnStrip F) (hi : ∀ i, Integrable (realPart F i))
    (he : edgeValue F = driver p (realPart F) b)
    (hw : ∀ i u, 0 ≤ realPart F i u)
    (hb : ∀ i u, 0 ≤ b i u) (hp : TailControl p)
    (hz : Lowest (realPart F) z) (hn : ∀ n, 0 ≤ z n) : Recurrence z := by
  have ht : ∀ᶠ n in atTop, ∀ a : Jet.Plane d,
      (amplitude a + 1/16)*inverseSquare n ≤ 1/4 := by
    apply eventually_all.mpr
    intro a
    exact (inverseSquare_zero.const_mul (amplitude a + 1/16)).eventually
      (gt_mem_nhds (by norm_num)) |>.mono fun _ hi => hi.le
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (ht.and hp)] with n h₀
  obtain ⟨a,ha⟩ := (hz (n+1)).1
  have hm := mass_lower h hi he hw hb (a,n+1) (h₀.2 a)
  rw [ha] at hm
  refine mass_coefficients (amplitude_one a) (inverseSquare_pos _) (h₀.1 a) (hn _) ?_
  apply le_trans _ hm
  exact add_le_add
    (mul_le_mul_of_nonneg_left (hz.horizontal_bound a n) (by linarith [h₀.1 a]))
    (mul_le_mul_of_nonneg_left (hz.vertical_bound a (n+1))
      (mul_nonneg (by linarith [amplitude_one a]) (inverseSquare_pos _).le))

end Kpz.ThermalState.Fusion
