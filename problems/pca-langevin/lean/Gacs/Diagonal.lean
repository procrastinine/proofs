import Gacs.Born

/-!
# Weighted probabilities at one coherent gate

For a diagonal observable, a comparison of labels on the support of the
matrix entries implies a comparison of expectations. This follows by
decomposing the observable into nested projections. The local comparison
then charges the part lost on clearing the affected bits at a different
rate from the largest possible change on those bits.
-/

noncomputable section

namespace Gacs.Hybrid

variable {Ω : Type*} [Fintype Ω]

/-- The unnormalized expectation of a diagonal observable in a vector state. -/
def score (v : Ket Ω) (p : Ω → ℝ) : ℝ := ∑ a, p a * ‖v a‖ ^ 2

theorem score_const (v : Ket Ω) (c : ℝ) : score v (fun _ => c) = c * ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  rfl

theorem score_mono {v : Ket Ω} {p q : Ω → ℝ} (h : ∀ a, p a ≤ q a) :
    score v p ≤ score v q :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (h a) (sq_nonneg _)

theorem score_add (v : Ket Ω) (p q : Ω → ℝ) :
    score v (fun a => p a + q a) = score v p + score v q := by
  simp [score, add_mul, Finset.sum_add_distrib]

theorem score_sub (v : Ket Ω) (p q : Ω → ℝ) :
    score v (fun a => p a - q a) = score v p - score v q := by
  simp [score, sub_mul, Finset.sum_sub_distrib]

theorem score_mul (v : Ket Ω) (p : Ω → ℝ) (c : ℝ) :
    score v (fun a => c * p a) = c * score v p := by
  simp [score, mul_assoc, Finset.mul_sum]

theorem score_indicator (v : Ket Ω) (B : Set Ω) :
    score v (B.indicator (fun _ => 1)) = ‖select B v‖ ^ 2 := by
  classical
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a ∈ B <;> simp [Set.indicator, select_apply, ha]

variable [DecidableEq Ω]

/-- A projection at the output can see only the indicated inputs. -/
theorem select_restrict (V : Ket Ω →+ Ket Ω) (v : Ket Ω) {B C : Set Ω}
    (h : ∀ a b, Entry V a b → b ∈ C → a ∈ B) :
    select C (V v) = select C (V (select B v)) := by
  classical
  ext b
  by_cases hc : b ∈ C
  case neg => simp [select_apply, hc]
  simp only [select_apply, hc, ite_true]
  by_contra hn
  have hv : V (v - select B v) b ≠ 0 := by
    rw [map_sub]
    exact sub_ne_zero.mpr hn
  obtain ⟨a,ha,he⟩ := entry_of_output hv
  have hb := h a b he hc
  apply ha
  simp [select_apply, hb]

theorem restriction_bound (V : Ket Ω →+ Ket Ω) (v : Ket Ω) (c : ℝ)
    (hc : ∀ w, ‖V w‖ ≤ ‖w‖ * c) {B C : Set Ω}
    (h : ∀ a b, Entry V a b → b ∈ C → a ∈ B) :
    ‖select C (V v)‖ ^ 2 ≤ ‖select B v‖ ^ 2 * c ^ 2 := by
  rw [select_restrict V v h, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) (le_trans ?_ (hc _)) 2
  exact_mod_cast select_le C (V (select B v))

omit [DecidableEq Ω] in
/-- Split an observable at its last two levels. -/
theorem score_clip (v : Ket Ω) (p : Ω → ℝ) (t m : ℝ) (ht : t ≤ m)
    (h : ∀ a, p a ≤ t ∨ p a = m) :
    score v p = score v (fun a => min (p a) t) +
      (m-t) * ‖select {a | t < p a} v‖ ^ 2 := by
  rw [← score_indicator, ← score_mul, ← score_add]
  congr 1
  ext a
  rcases h a with ha|ha
  · simp [min_eq_left ha, Set.indicator, not_lt.mpr ha]
  · rcases ht.eq_or_lt with he|he
    · simp [ha, he]
    · simp [ha, min_eq_right ht, Set.indicator, he]

/-- Layer by layer, a bound on the norm passes to weights that can only
decrease along the nonzero entries. -/
theorem diagonal_bound (V : Ket Ω →+ Ket Ω) (v : Ket Ω) (c : ℝ)
    (hc : ∀ w, ‖V w‖ ≤ ‖w‖ * c) (p q : Ω → ℝ) (hp : ∀ a, 0 ≤ p a) (hq : ∀ b, 0 ≤ q b)
    (h : ∀ a b, Entry V a b → q b ≤ p a) :
    score (V v) q ≤ score v p * c ^ 2 := by
  classical
  let R := Finset.univ.image p ∪ Finset.univ.image q
  let s := R.filter fun x => 0 < x
  have hs : ∀ x ∈ s, 0 < x := fun x hx => (Finset.mem_filter.mp hx).2
  have ep : ∀ a, p a ∈ insert 0 s := by
    intro a
    rcases (hp a).eq_or_lt with he|he
    · simp [← he]
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), he⟩)
  have eq : ∀ a, q a ∈ insert 0 s := by
    intro a
    rcases (hq a).eq_or_lt with he|he
    · simp [← he]
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), he⟩)
  suffices hh : ∀ (T : Finset ℝ), (∀ x ∈ T, 0 < x) →
      ∀ p q : Ω → ℝ, (∀ a, p a ∈ insert 0 T) → (∀ a, q a ∈ insert 0 T) →
        (∀ a b, Entry V a b → q b ≤ p a) → score (V v) q ≤ score v p * c ^ 2 from
    hh s hs p q ep eq h
  intro T
  induction T using Finset.induction_on_max with
  | empty =>
    intro _ f g hf hg _
    simp at hf hg
    simp [score, hf, hg]
  | insert m T hm ih =>
    intro hT f g hf hg he
    let t := (insert (0:ℝ) T).max' (by simp)
    have ht : t ∈ insert 0 T := Finset.max'_mem _ _
    have ht' : t ≤ m := by
      rcases Finset.mem_insert.mp ht with h'|h'
      · rw [h']; exact (hT m (Finset.mem_insert_self ..)).le
      · exact (hm t h').le
    have hclip (x : ℝ) (hx : x ∈ insert 0 (insert m T)) :
        (x ≤ t ∨ x = m) ∧ min x t ∈ insert 0 T := by
      rw [Finset.insert_comm] at hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact ⟨Or.inr rfl, by rwa [min_eq_right ht']⟩
      · have hxt := Finset.le_max' _ x hx
        exact ⟨Or.inl hxt, by rwa [min_eq_left hxt]⟩
    have hi := ih (fun x hx => hT x (Finset.mem_insert_of_mem hx))
      (fun a => min (f a) t) (fun b => min (g b) t)
      (fun a => (hclip _ (hf a)).2) (fun b => (hclip _ (hg b)).2)
      (fun a b hab => min_le_min (he _ _ hab) le_rfl)
    have hr := restriction_bound V v c hc (B := {a | t < f a}) (C := {b | t < g b})
      (fun a b hab hb => lt_of_lt_of_le hb (he a b hab))
    rw [score_clip (V v) g t m ht' (fun a => (hclip _ (hg a)).1),
      score_clip v f t m ht' (fun a => (hclip _ (hf a)).1), add_mul, mul_assoc (m-t)]
    exact add_le_add hi (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr ht'))

end Gacs.Hybrid

namespace Gacs.Hybrid

variable {Ω : Type*} [Fintype Ω]

theorem weighted_square (a b : ℂ) {u : ℝ} (hu : 0 < u) :
    ‖a‖^2 ≤ (1+u) * ‖b‖^2 + (1+u⁻¹) * ‖a-b‖^2 := by
  have ht : ‖a‖ ≤ ‖b‖ + ‖a-b‖ := by simpa [add_comm] using norm_add_le (a-b) b
  apply (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
  have hh := div_nonneg (sq_nonneg (u*‖b‖ - ‖a-b‖)) hu.le
  exact sub_nonneg.mp (le_trans hh (le_of_eq (by field_simp; ring)))

theorem score_triangle (x y : Ket Ω) (q : Ω → ℝ) (hq : ∀ a, 0 ≤ q a)
    {u : ℝ} (hu : 0 < u) :
    score x q ≤ (1+u)*score y q + (1+u⁻¹)*score (x-y) q := by
  unfold score
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  have ht := mul_le_mul_of_nonneg_left (weighted_square (x a) (y a) hu) (hq a)
  rw [mul_add, mul_left_comm (q a), mul_left_comm (q a) (1+u⁻¹)] at ht
  exact ht

namespace Circuit

variable [DecidableEq Ω] (c : Circuit (Ket Ω))

theorem compare_pos (i : ℕ) (v : Ket Ω) (p q m n R : Ω → ℝ)
    (hm : ∀ a, 0 ≤ m a) (hp : ∀ a, m a ≤ p a) (hq : ∀ b, n b ≤ q b)
    (hR : ∀ a, 0 ≤ R a)
    (ha : ∀ a b, Entry (c.actual i) a b → n b = m a ∧ q b - n b ≤ R a)
    (hr : ∀ a b, Entry (c.ideal i) a b → n b = m a ∧ q b ≤ p a ∧ q b - n b ≤ R a)
    {u : ℝ} (hu : 0 < u) :
    score (c.actual i v) q ≤ score v
      (fun a => p a + u * (p a - m a) + ((1+u⁻¹) * (c.cost i:ℝ)^2) * R a) := by
  have h₀ := diagonal_bound (c.actual i) v 1
    (fun w => by rw [mul_one]; exact_mod_cast c.actual_le i w)
    m (fun b => max 0 (n b)) hm (fun _ => le_max_left _ _)
    (fun a b hab => max_le (hm a) (ha a b hab).1.le)
  have h₁ := diagonal_bound (c.ideal i) v 1
    (fun w => by rw [mul_one]; exact_mod_cast c.ideal_le i w)
    (fun a => p a - m a) (fun b => q b - n b)
    (fun a => sub_nonneg.mpr (hp _)) (fun b => sub_nonneg.mpr (hq _))
    (fun a b hab => sub_le_sub (hr a b hab).2.1 (hr a b hab).1.ge)
  have h₂ := diagonal_bound (c.actual i - c.ideal i) v (c.cost i:ℝ)
    (fun w => by rw [AddMonoidHom.sub_apply]; exact_mod_cast c.diff_le i w)
    R (fun b => q b - n b) hR (fun b => sub_nonneg.mpr (hq _)) (by
      rintro a b ⟨z,hz⟩
      by_cases he : Entry (c.actual i) a b
      · exact (ha a b he).2
      apply (hr a b _).2.2
      exact ⟨z, fun hk => hz (by
        have ht : c.actual i (EuclideanSpace.single a z) b = 0 :=
          not_not.mp fun h => he ⟨z,h⟩
        simp [ht, hk])⟩)
  simp only [one_pow, mul_one, score_sub, AddMonoidHom.sub_apply] at h₀ h₁ h₂
  have h₃ := score_triangle (c.actual i v) (c.ideal i v)
    (fun b => q b - n b) (fun b => sub_nonneg.mpr (hq _)) hu
  simp only [score_sub] at h₃
  have hn := (score_mono (v := c.actual i v) (p := n) fun b => le_max_right (0:ℝ) (n b)).trans h₀
  have hh := h₃.trans (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (mul_le_mul_of_nonneg_left h₂ (by positivity)))
  rw [score_add, score_add, score_mul, score_mul, score_sub]
  linarith

end Circuit
end Gacs.Hybrid

namespace Gacs.Hybrid.Circuit

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (c : Circuit (Ket Ω))

/-- A diagonal observable at the output can be paid for by charging one term
per present discrepancy and another for any change that the gate can make.
The two free coefficients can be chosen separately for every operation. -/
theorem compare (i : ℕ) (v : Ket Ω) (p q m n R : Ω → ℝ)
    (hm : ∀ a, 0 ≤ m a) (hp : ∀ a, m a ≤ p a) (hq : ∀ b, n b ≤ q b)
    (hR : ∀ a, 0 ≤ R a)
    (ha : ∀ a b, Entry (c.actual i) a b → n b = m a ∧ q b - n b ≤ R a)
    (hr : ∀ a b, Entry (c.ideal i) a b → n b = m a ∧ q b ≤ p a ∧ q b - n b ≤ R a)
    (u w : ℝ) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (huw : (c.cost i:ℝ)^2 * (1+u) ≤ w*u) :
    score (c.actual i v) q ≤ score v
      (fun a => p a + u * (p a - m a) + w * R a) := by
  rcases hu.eq_or_lt with rfl | h
  · simp only [add_zero, mul_one, mul_zero] at huw
    have hz : (c.cost i:ℝ) = 0 := by nlinarith
    have he : c.actual i = c.ideal i := by
      ext x
      have hf : ‖c.actual i x - c.ideal i x‖ ≤ ‖x‖*(c.cost i:ℝ) := by
        exact_mod_cast c.diff_le i x
      rw [hz, mul_zero] at hf
      exact congrArg (fun w : Ket Ω => w _) (sub_eq_zero.mp (norm_le_zero_iff.mp hf))
    rw [he]
    have H := diagonal_bound (c.ideal i) v 1
      (fun y => by rw [mul_one]; exact_mod_cast c.ideal_le i y) p (fun b => max 0 (q b))
      (fun a => (hm a).trans (hp a)) (fun b => le_max_left _ _)
      (fun a b hab => max_le ((hm a).trans (hp a)) (hr _ _ hab).2.1)
    rw [one_pow, mul_one] at H
    refine ((score_mono (v := c.ideal i v) (p := q)
      fun b => le_max_right (0:ℝ) (q b)).trans H).trans (score_mono ?_)
    intro a
    rw [zero_mul, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg hw (hR a))
  · refine (c.compare_pos i v p q m n R hm hp hq hR ha hr h).trans (score_mono ?_)
    intro a
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_right _ (hR a)
    rw [← mul_le_mul_iff_left₀ h]
    convert huw using 1
    field_simp
    ring

end Gacs.Hybrid.Circuit
