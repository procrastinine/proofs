import Kpz.Defs

/-!
# Separating a continuous velocity signal from atoms

For each n choose n disjoint velocity windows. If every window receives
at least b/n of signal, no fixed summable family of point contributions
can dominate it. Truncating each contribution at b/n gives a short proof
even when the velocities form a dense set.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion


variable {ι : Type*} {n : ℕ}

/-- Half the width of one velocity window. -/
def radius (n : ℕ) : ℝ := (3 * (n : ℝ))⁻¹

def center (j : Fin n) : ℝ := 1 + (3 * (j.val : ℝ) + 1) * radius n

def window (j : Fin n) : Set ℝ := {x | |x - center j| ≤ radius n}

lemma radius_pos (hn : 0 < n) : 0 < radius n := by unfold radius; positivity

lemma window_bounds (j : Fin n) {x : ℝ} (hx : x ∈ window j) :
    1 ≤ x ∧ x ≤ 2 := by
  have hn := j.pos
  have hj : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have hr := radius_pos hn
  have he : 3 * (n:ℝ) * radius n = 1 := mul_inv_cancel₀ (by positivity)
  change |x - center j| ≤ radius n at hx
  obtain ⟨h,h'⟩ := abs_le.mp hx
  unfold center at h h'
  exact ⟨by nlinarith [Nat.cast_nonneg (α:=ℝ) j.val],by nlinarith⟩

lemma window_unique {j l : Fin n} {x : ℝ} (hj : x ∈ window j) (hl : x ∈ window l) :
    j = l := by
  have hr := radius_pos j.pos
  change |x - center j| ≤ radius n at hj
  change |x - center l| ≤ radius n at hl
  obtain ⟨h,h'⟩ := abs_le.mp hj
  obtain ⟨g,g'⟩ := abs_le.mp hl
  unfold center at h h' g g'
  rcases lt_trichotomy j.val l.val with hlt | he | hgt
  · have : (j.val:ℝ)+1 ≤ (l.val:ℝ) := by exact_mod_cast hlt
    nlinarith
  · exact Fin.ext he
  · have : (l.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast hgt
    nlinarith

open scoped Classical

def localizedMass (w a : ι → ℝ) (j : Fin n) (i : ι) : ℝ :=
  if w i ∈ window j then a i else 0

variable {w a : ι → ℝ} {b : ℝ}

lemma localized_nonneg (ha : ∀ i, 0 ≤ a i) (j : Fin n) (i : ι) :
    0 ≤ localizedMass w a j i := by
  unfold localizedMass
  split <;> simp [ha]

lemma localized_le (ha : ∀ i, 0 ≤ a i) (j : Fin n) (i : ι) :
    localizedMass w a j i ≤ a i := by
  unfold localizedMass
  split <;> simp [ha]

lemma localized_summable (ha : ∀ i, 0 ≤ a i) (hs : Summable a) (j : Fin n) :
    Summable (localizedMass w a j) :=
  Summable.of_nonneg_of_le (localized_nonneg ha j) (localized_le ha j) hs

lemma localized_total (ha : ∀ i, 0 ≤ a i) (i : ι) :
    (∑ j : Fin n, localizedMass w a j i) ≤ a i := by
  by_cases h : ∃ j : Fin n, w i ∈ window j
  · obtain ⟨j,hj⟩ := h
    rw [Finset.sum_eq_single j]
    · exact localized_le ha j i
    · intro l _ hl
      exact ite_eq_right (fun he => hl (window_unique he hj))
    · simp
  · push Not at h
    simpa [localizedMass,h] using ha i

private lemma cap (ha : ∀ i, 0 ≤ a i) (hs : Summable a) (hb : 0 ≤ b)
    {j : Fin n} (h : b ≤ ∑' i, localizedMass w a j i) :
    b ≤ ∑' i, localizedMass w (fun i => min b (a i)) j i := by
  have hh : ∀ i, 0 ≤ min b (a i) := fun i => le_min hb (ha i)
  by_cases hbig : ∃ i, w i ∈ window j ∧ b ≤ a i
  · obtain ⟨i,hi,hi'⟩ := hbig
    have ht : Summable (fun i => min b (a i)) :=
      Summable.of_nonneg_of_le hh (fun _ => min_le_right _ _) hs
    simpa [localizedMass,hi,min_eq_left hi'] using
      (localized_summable (w:=w) hh ht j).le_tsum i (fun t _ => localized_nonneg hh j t)
  · push Not at hbig
    refine h.trans (le_of_eq (tsum_congr fun i => ?_))
    unfold localizedMass
    split
    · rename_i hi
      exact (min_eq_right (hbig i hi).le).symm
    · rfl

/-- No summable collection of atoms dominates a positive density on
the interval. Finite and countable collections are covered together. -/
theorem no_atomic_domination (ha : ∀ i, 0 ≤ a i) (hs : Summable a) (hb : 0 < b)
    (h : ∀ n : ℕ, ∀ j : Fin n, b / n ≤ ∑' i, localizedMass w a j i) : False := by
  let g := fun n : ℕ => fun i => min (b / n) (a i)
  have hg (n : ℕ) : ∀ i, 0 ≤ g n i :=
    fun i => le_min (by positivity) (ha i)
  have hg' (n : ℕ) : Summable (g n) :=
    Summable.of_nonneg_of_le (hg n) (fun _ => min_le_right _ _) hs
  have hc : Tendsto (fun n : ℕ => ∑' i, g n i) atTop (𝓝 0) := by
    rw [← tsum_zero (β:=ι) (α:=ℝ)]
    refine tendsto_tsum_of_dominated_convergence hs (fun i => ?_) ?_
    · have ht : Tendsto (fun n : ℕ => b / (n:ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa only [min_eq_left (ha i)] using ht.min (tendsto_const_nhds (x:=a i))
    · exact Eventually.of_forall fun n i =>
        (Real.norm_of_nonneg (hg n i)).le.trans (min_le_right _ _)
  obtain ⟨n,hn,hl⟩ := ((eventually_gt_atTop (0:ℕ)).and (hc.eventually (gt_mem_nhds hb))).exists
  apply hl.not_ge
  calc
    b = ∑ _j : Fin n, b / n := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]
    _ ≤ ∑ j : Fin n, ∑' i, localizedMass w (g n) j i :=
      sum_le_sum fun j _ => cap ha hs (by positivity) (h n j)
    _ = ∑' i, ∑ j : Fin n, localizedMass w (g n) j i :=
      (Summable.tsum_finsetSum (fun j _ => localized_summable (w:=w) (hg n) (hg' n) j)).symm
    _ ≤ ∑' i, g n i := Summable.tsum_le_tsum (localized_total (hg n))
      (summable_sum fun j _ => localized_summable (hg n) (hg' n) j) (hg' n)

end Kpz.ModeExclusion
