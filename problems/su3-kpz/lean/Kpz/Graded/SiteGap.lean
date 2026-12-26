import Kpz.Graded.SiteScalar

/-!
# Uniform contraction at a single site

Each even colour has the same mean occupation. Since at most d particles
are odd, this gives a lower bound on the mean. A pair of occupations
with sum at most s satisfies 4xy ≤ s(x + y), giving the gap.
-/

noncomputable section

open Matrix Finset Kpz.Rows Kpz.CurrentBound Kpz.LaxFamily

namespace Kpz.Graded

variable {d : ℕ} {odd : Fin d → Prop} [DecidablePred odd] {s : ℕ}

lemma occupation_bounds {a b : Fin d} (ha : ¬odd a) (hb : ¬odd b) (hab : a ≠ b)
    (hs : 2 * d ≤ s) :
    (s : ℝ) * Fintype.card (Sec odd s) ≤ 2 * d * occupationSum odd s a ∧
    occupationSum odd s a ≤ (s : ℝ) * Fintype.card (Sec odd s) ∧
    2 * jointSum odd s a b ≤ s * occupationSum odd s a := by
  have h : (numEven odd : ℝ) * occupationSum odd s a =
      ∑ x : Sec odd s, (evenCount s x : ℝ) := by
    apply Complex.ofReal_injective
    push_cast
    rw [← trace_occupation, ← show trace (evenNum odd s) =
        numEven odd * trace ((reg odd s).e a a) from by
      rw [evenNum, trace_sum, sum_congr rfl fun i hi => trace_num s (mem_filter.mp hi).2 ha,
        sum_const, nsmul_eq_mul]; rfl, evenNum_eq, trace_diagonal]
  refine ⟨?_, ?_, ?_⟩
  · have hn : (numEven odd : ℝ) ≤ d := by
      exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin d)
    have ht : 0 ≤ occupationSum odd s a := by unfold occupationSum; positivity
    calc _ = ∑ _x : Sec odd s, (s : ℝ) := by simp [nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x : Sec odd s, 2 * (evenCount s x : ℝ) := by
        refine sum_le_sum fun x _ => ?_
        have := le_evenCount s x
        exact_mod_cast (by omega : s ≤ 2 * evenCount s x)
      _ ≤ _ := by rw [← mul_sum, ← h, mul_assoc]; gcongr
  · unfold occupationSum
    exact (sum_le_card_nsmul _ _ _ fun x _ => (show (cnt odd a x.1 : ℝ) ≤ s by
      exact_mod_cast count_le odd s a x)).trans (by rw [card_univ, nsmul_eq_mul, mul_comm])
  · have eq : occupationSum odd s a = occupationSum odd s b := by
      apply Complex.ofReal_injective
      rw [← trace_occupation, ← trace_occupation, trace_num s ha hb]
    have hsum : 4 * jointSum odd s a b ≤ s * (occupationSum odd s a + occupationSum odd s b) := by
      rw [occupationSum, occupationSum, jointSum, ← sum_add_distrib, mul_sum, mul_sum]
      refine sum_le_sum fun x _ => ?_
      have hk : cnt odd a x.1 + cnt odd b x.1 ≤ s := by
        have e := sum_le_sum_of_subset_of_nonneg (f := fun i => cnt odd i x.1)
          (subset_univ ({a, b} : Finset (Fin d))) (fun _ _ _ => Nat.zero_le _)
        rwa [sum_pair hab, sum_cnt] at e
      have hk' : (cnt odd a x.1 : ℝ) + cnt odd b x.1 ≤ s := by exact_mod_cast hk
      nlinarith [sq_nonneg ((cnt odd a x.1 : ℝ) - cnt odd b x.1),
        mul_le_mul_of_nonneg_right hk' (show 0 ≤ (cnt odd a x.1 : ℝ) + cnt odd b x.1 by positivity)]
    rw [← eq] at hsum
    linarith

def siteRate (d : ℕ) := 1 - 1 / (16 * (d : ℝ))

lemma siteRate_mem [NeZero d] : siteRate d ∈ Set.Ico 0 1 := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (NeZero.pos d)
  unfold siteRate
  constructor
  · rw [sub_nonneg, div_le_iff₀ (by positivity)]; linarith
  · exact sub_lt_self _ (by positivity)

lemma multiplier_bounds [NeZero d] {D t b : ℝ} (hD : 0 < D) (hs : 4 ≤ s)
    (ht : 0 ≤ t) (hb : 0 ≤ b) (ht₁ : (s : ℝ) * D ≤ 2 * d * t)
    (ht₂ : t ≤ s * D) (hb' : 2 * b ≤ s * t) :
    0 ≤ multiplier s D t b ∧ multiplier s D t b ≤ siteRate d := by
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have hs' : (4 : ℝ) ≤ s := by exact_mod_cast hs
  have hw := wt_pos s s
  obtain ⟨hw₁, hw₂⟩ := wt_self (s := s) (by omega)
  rw [multiplier, siteRate]
  constructor
  · apply div_nonneg _ (by positivity)
    have h1 : (s : ℝ)^2 ≤ wt s s - s := by unfold wt; nlinarith [sq_nonneg ((s : ℝ) - 1)]
    nlinarith [mul_le_mul_of_nonneg_right h1 hD.le, mul_le_mul_of_nonneg_left ht₂ (Nat.cast_nonneg s)]
  · rw [div_le_iff₀ (by positivity), sub_mul 1 (1 / (16 * (d : ℝ))), one_mul, div_mul_eq_mul_div, one_mul]
    rw [le_sub_comm, div_le_iff₀ (by positivity)]
    have h1 : (s : ℝ) * t ≤ 4 * ((s - 1 : ℝ) * t - b) := by
      nlinarith [mul_le_mul_of_nonneg_right hs' ht]
    nlinarith [mul_le_mul_of_nonneg_left ht₁ (Nat.cast_nonneg s),
      mul_le_mul_of_nonneg_left h1 hd.le, mul_le_mul_of_nonneg_right hw₂ hD.le,
      mul_nonneg hd.le (mul_nonneg (Nat.cast_nonneg s) hD.le)]

theorem site_gap [NeZero d] (hs : 4 ≤ s) (hd : 2 * d ≤ s)
    {q : Matrix (Fin d) (Fin d) ℂ} (hq : OnEven odd q) (hH : qᴴ = q) (ht : trace q = 0) (hne : q ≠ 0) :
    ∃ c : ℂ, ‖c‖ ≤ siteRate d ∧ siteMap (gate odd s s) q = c • q := by
  have hneven := (total_size s hq hH ht hne).1
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hneven
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  have := nonempty_sec odd ha' s
  obtain ⟨h₁, h₂, h₃⟩ := occupation_bounds ha' hb' hab hd
  obtain ⟨hl, hu⟩ := multiplier_bounds (d := d) (by positivity) hs
    (by unfold occupationSum; positivity) (by unfold jointSum; positivity) h₁ h₂ h₃
  refine ⟨_, ?_, siteMap_eigen s ha' (fun i j hi hj hij => siteMap_coeff s ha' hb' hab hi hj hij) hq ht⟩
  rw [Complex.norm_real, Real.norm_of_nonneg hl]
  exact hu

end Kpz.Graded
