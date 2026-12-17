import Kpz.ModeExclusion.PulseLower

/-!
# The fourth-cumulant sum test for countably many modes

The order of limits is represented by a product of filters with the
inner cutoff depending on the outer one. A uniform bound on each
mode allows dominated convergence, regardless of the distribution
of drift velocities.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}
variable {r : ℝ≥0}


variable {ι : Type*} {α : ι → ℝ} {F : Kernel} {G : ι → Kernel} {M : ℝ}

theorem UpperZero.series (hm : 0 ≤ M) (hs : Summable fun i => α i^2)
    (hb : ∀ i t N, spatial (G i) t N ≤ M)
    (h : ∀ i, UpperZero (spatial (G i)))
    (he : ∀ t x : ℝ, 0 < t → HasSum (fun i => α i^4 * G i t x) (F t x)) :
    UpperZero (sumTest F) := by
  let g := fun z : ℕ × ℕ => fun i => α i^4 * max 0 (spatial (G i) z.1 z.2)
  let a := fun i => α i^4 * M
  have ha : Summable a := (summable_fourth hs).mul_right M
  have hg (z : ℕ × ℕ) (i : ι) : 0 ≤ g z i := mul_nonneg (by positivity) (le_max_left _ _)
  have h₁ (z : ℕ × ℕ) (i : ι) : g z i ≤ a i :=
    mul_le_mul_of_nonneg_left (max_le hm (hb _ _ _)) (by positivity)
  have h₂ (t N : ℕ) :
      HasSum (fun i => α i^4 * spatial (G i) t N) (spatial F t N) := by
    by_cases ht : t = 0
    · simp [spatial,ht]
    · simp only [spatial,ite_eq_right ht]
      exact grid_additive (fun x => he t x (by exact_mod_cast Nat.pos_of_ne_zero ht)) N
  let b := fun z : ℕ × ℕ => ∑' i, g z i
  have h₃ (t N : ℕ) : spatial F t N ≤ b (t,N) := by
    have hs' := h₂ t N
    rw [← hs'.tsum_eq]
    exact hs'.summable.tsum_le_tsum
      (fun i => mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
      (Summable.of_nonneg_of_le (hg _) (h₁ _) ha)
  have h₄ : Tendsto b (atTop.curry atTop) (𝓝 0) := by
    rw [show (0:ℝ) = ∑' _i : ι, (0:ℝ) by simp]
    refine tendsto_tsum_of_dominated_convergence (g:=fun _ => 0) ha (fun i => ?_) ?_
    · have h₅ : Tendsto (fun z : ℕ × ℕ => max 0 (spatial (G i) z.1 z.2))
          (atTop.curry atTop) (𝓝 0) := by
        refine tendsto_order.mpr ⟨fun _ h₆ => Eventually.of_forall
          (fun z => h₆.trans_le (le_max_left _ _)),fun ε hε => ?_⟩
        rw [eventually_curry_iff]
        filter_upwards [h i (ε/2) (half_pos hε)] with t ht
        filter_upwards [ht] with N hN
        exact max_lt hε (lt_of_le_of_lt hN (half_lt_self hε))
      simpa only [g,mul_zero] using h₅.const_mul (α i^4)
    · exact Eventually.of_forall fun z i => (Real.norm_of_nonneg (hg z i)).le.trans (h₁ z i)
  apply UpperZero.average (M:=∑' i, a i)
  · intro ε hε
    filter_upwards [eventually_curry_iff.mp (h₄.eventually (gt_mem_nhds hε))] with t ht
    filter_upwards [ht] with N hN
    exact (h₃ t N).trans hN.le
  · intro t N
    exact (h₃ t N).trans
      ((Summable.of_nonneg_of_le (hg _) (h₁ _) ha).tsum_le_tsum (h₁ _) ha)

theorem Stationary.spatial_upper {Z : Process Ω} (h : Stationary μ Z 1) (t N : ℕ) :
    spatial (statistic μ (change Z)) t N ≤ 14*budget 1 + 12*(budget 1)^2 := by
  by_cases ht : t = 0
  · rw [spatial,ite_eq_left ht]
    norm_num [budget]
  obtain ⟨_,_,hc⟩ := h.components (t:=t) (by exact_mod_cast Nat.pos_of_ne_zero ht)
  rw [spatial,ite_eq_right ht]
  exact le_of_abs_le (hc.grid_bound N)

variable {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} {B : Process Ω'}
    {Z : ι → Process Ω}

/-- The extra independent Gaussian noise in `IndependentSum` may
vary arbitrarily with both time and position. -/
theorem IndependentSum.nonpositive [Countable ι] (h : IndependentSum μ Z α ν B)
    (hs : Summable fun i => α i^2)
    (hz : ∀ i, Stationary μ (Z i) 1)
    (hq : ∀ i, UpperZero (spatial (statistic μ (change (Z i))))) :
    UpperZero (sumTest (statistic ν B)) := by
  exact UpperZero.series (G:=fun i => statistic μ (change (Z i)))
    (M:=14*budget 1 + 12*(budget 1)^2) (by norm_num [budget]) hs
    (fun i => (hz i).spatial_upper) hq (h.cumulants hs hz)

end Kpz.ModeExclusion
