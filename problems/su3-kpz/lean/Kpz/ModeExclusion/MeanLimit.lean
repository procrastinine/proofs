import Kpz.ModeExclusion.Independent

/-!
# Fourth-mean convergence of countable independent sums

Summability of the variances and of the fourth cumulants makes the
tails small in fourth mean. Hence whenever the series is specified
as a limit in probability, its fourth cumulant is exactly the sum of
the individual fourth cumulants. An independent Gaussian term is
allowed throughout.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}

variable {ι : Type*} {Z : ι → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
lemma norm_power {n : ℕ} (hn : n ≠ 0) (he : Even n)
    (hx : MemLp X (n:ℝ≥0∞) μ) : ‖hx.toLp X‖ ^ n = raw μ X n := by
  have hp : 0 ≤ raw μ X n := raw_nonnegative he
  rw [Lp.norm_toLp,hx.eLpNorm_eq_integral_rpow_norm (by exact_mod_cast hn)
    (by simp),ENNReal.toReal_natCast]
  simp only [Real.rpow_natCast,Real.norm_eq_abs,he.pow_abs]
  unfold raw at hp ⊢
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hp _),Real.rpow_inv_natCast_pow hp hn]

omit [IsProbabilityMeasure μ] in
lemma lp_sum {p : ℝ≥0∞} (hz : ∀ i, MemLp (Z i) p μ) (s : Finset ι)
    (h : MemLp (∑ i ∈ s, Z i) p μ) :
    (∑ i ∈ s, (hz i).toLp (Z i)) = h.toLp _ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : MemLp (∑ i ∈ s, Z i) p μ := by
      exact memLp_finsetSum' s (fun i _ => hz i)
    rw [sum_insert hi,ih hs,← MemLp.toLp_add]
    simp only [sum_insert hi]

local instance : Fact (1 ≤ ((↑(2:ℕ)):ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ ((↑(4:ℕ)):ℝ≥0∞)) := ⟨by norm_num⟩

lemma sum_in_second (hz : ∀ i, Centered μ (Z i)) (hi : iIndepFun Z μ)
    (h₂ : Summable fun i => raw μ (Z i) 2) :
    Summable fun i => ((hz i).fourth.mono_exponent
      (by norm_num : ((↑(2:ℕ)):ℝ≥0∞) ≤ 4)).toLp (Z i) := by
  refine summable_iff_vanishing_norm.mpr fun ε hε => ?_
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp h₂ (ε^2) (by positivity)
  refine ⟨s,fun t ht => ?_⟩
  have h := (centered_sum hz t).fourth.mono_exponent
    (by norm_num : ((↑(2:ℕ)):ℝ≥0∞) ≤ 4)
  rw [lp_sum _ t h]
  have he := norm_power (n:=2) (by decide) (by decide) h
  rw [(independent_sum hz hi t).1] at he
  have hu := lt_of_le_of_lt (le_abs_self _) (hs t ht)
  nlinarith

lemma sum_in_fourth (hz : ∀ i, Centered μ (Z i)) (hi : iIndepFun Z μ)
    (h₂ : Summable fun i => raw μ (Z i) 2) (h₄ : Summable fun i => cumulant μ (Z i)) :
    Summable fun i => ((hz i).fourth.mono_exponent
      (by norm_num : ((↑(4:ℕ)):ℝ≥0∞) ≤ 4)).toLp (Z i) := by
  classical
  refine summable_iff_vanishing_norm.mpr fun ε hε => ?_
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp h₂ (ε^2/3) (by positivity)
  obtain ⟨u,hu⟩ := summable_iff_vanishing_norm.mp h₄ (ε^4/2) (by positivity)
  refine ⟨s ∪ u,fun t ht => ?_⟩
  have h := (centered_sum hz t).fourth.mono_exponent
    (by norm_num : ((↑(4:ℕ)):ℝ≥0∞) ≤ 4)
  rw [lp_sum _ t h]
  have he := norm_power (n:=4) (by decide) (by decide) h
  obtain ⟨hs',hu'⟩ := independent_sum hz hi t
  rw [cumulant,← he,hs'] at hu'
  have hr := hs t (disjoint_union_right.mp ht).1
  have hk := hu t (disjoint_union_right.mp ht).2
  rw [Real.norm_eq_abs] at hr hk
  have hr' := pow_lt_pow_left₀ hr (abs_nonneg _) (by decide : 2 ≠ 0)
  rw [sq_abs] at hr'
  by_contra! hge
  have ht' := pow_le_pow_left₀ hε.le hge 4
  nlinarith [(abs_lt.mp hk).2]

omit [IsProbabilityMeasure μ] in
lemma lp_series_limit [Countable ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hz : ∀ i, MemLp (Z i) p μ) (hx : MemLp X p μ)
    (hs : Summable fun i => (hz i).toLp (Z i))
    (hl : TendstoInMeasure μ (fun s : Finset ι => X + ∑ i ∈ s, Z i) atTop Y) :
    ∃ hy : MemLp Y p μ, Tendsto
      (fun s : Finset ι => (hx.add (memLp_finsetSum' s (fun i _ => hz i))).toLp _)
      atTop (𝓝 (hy.toLp Y)) := by
  let U := hx.toLp X + ∑' i, (hz i).toLp (Z i)
  have hm (s : Finset ι) : MemLp (∑ i ∈ s, Z i) p μ :=
    memLp_finsetSum' s (fun i _ => hz i)
  have ht : Tendsto (fun s => (hx.add (hm s)).toLp _) atTop (𝓝 U) := by
    refine ((tendsto_const_nhds (x:=hx.toLp X)).add hs.hasSum).congr (fun s => ?_)
    change hx.toLp X + ∑ i ∈ s, (hz i).toLp (Z i) = _
    rw [lp_sum hz s (hm s),← MemLp.toLp_add]
  have hy : (U : Ω → ℝ) =ᵐ[μ] Y := tendstoInMeasure_ae_unique
    ((tendstoInMeasure_of_tendsto_Lp ht).congr_left
      (fun s => (hx.add (hm s)).coeFn_toLp)) hl
  have hY := (Lp.memLp U).ae_eq hy
  refine ⟨hY,?_⟩
  have he : hY.toLp Y = U := Lp.ext (hY.coeFn_toLp.trans hy.symm)
  rw [he]
  exact ht

omit [IsProbabilityMeasure μ] in
lemma raw_limit [Countable ι] {n : ℕ} [Fact (1 ≤ (n:ℝ≥0∞))] (hn : n ≠ 0) (he : Even n)
    (hz : ∀ i, MemLp (Z i) (n:ℝ≥0∞) μ) (hx : MemLp X (n:ℝ≥0∞) μ)
    (hs : Summable fun i => (hz i).toLp (Z i))
    (hl : TendstoInMeasure μ (fun s : Finset ι => X + ∑ i ∈ s, Z i) atTop Y) :
    Tendsto (fun s : Finset ι => raw μ (X + ∑ i ∈ s, Z i) n) atTop (𝓝 (raw μ Y n)) := by
  obtain ⟨_,ht⟩ := lp_series_limit hz hx hs hl
  simpa only [norm_power hn he] using ht.norm.pow n


theorem independent_limit [Countable ι] (hz : ∀ i, Centered μ (Z i)) (hi : iIndepFun Z μ)
    (h₂ : Summable fun i => raw μ (Z i) 2) (h₄ : Summable fun i => cumulant μ (Z i))
    (hx : Centered μ X) (hg : cumulant μ X = 0)
    (ho : ∀ s : Finset ι, IndepFun X (∑ i ∈ s, Z i) μ)
    (hl : TendstoInMeasure μ (fun s : Finset ι => X + ∑ i ∈ s, Z i) atTop Y) :
    HasSum (fun i => cumulant μ (Z i)) (cumulant μ Y) := by
  have hh₂ := raw_limit (n:=2) (by decide) (by decide)
    (fun i => (hz i).fourth.mono_exponent (by norm_num)) (hx.fourth.mono_exponent (by norm_num)) (sum_in_second hz hi h₂) hl
  have hh₄ := raw_limit (n:=4) (by decide) (by decide)
    (fun i => (hz i).fourth.mono_exponent (by norm_num)) (hx.fourth.mono_exponent (by norm_num)) (sum_in_fourth hz hi h₂ h₄) hl
  change Tendsto _ atTop _
  refine (hh₄.sub ((hh₂.pow 2).const_mul 3)).congr (fun s => ?_)
  change cumulant μ (X + ∑ i ∈ s, Z i) = _
  rw [hx.cumulant_add (centered_sum hz s) (ho s),hg,zero_add,(independent_sum hz hi s).2]

end Kpz.ModeExclusion
