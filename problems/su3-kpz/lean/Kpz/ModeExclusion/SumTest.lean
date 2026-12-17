import Kpz.ModeExclusion.BlockTransfer

/-!
# Separation by a spatial sum of fourth cumulants

A stationary field with one almost conserved scalar charge of
nonzero overlap has a strictly positive signal. Any independent
sum of modes with the unit-time variational and absolute continuity
properties has nonpositive signal. The observation frames can move
at arbitrary speeds and the sum can include independent Gaussian
noise.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}
variable {r : ℝ≥0}


variable {Z : Process Ω}

def quadratic (μ : Measure Ω) (Z : Process Ω) (t x y : ℝ) :=
  ∫ ω, square 1 (Z t x ω) * square 1 (Z 0 y ω) ∂μ

/-- Unit-time information is only used for the two squared
increments. The height control concerns each fixed time, with
no uniformity in time required. -/
structure GrowthMode (μ : Measure Ω) (Z : Process Ω) : Prop where
  stationary : Stationary μ Z 1
  gaussian : GaussianSnapshot μ Z
  height : HeightControl μ Z
  scale : ∃ (k : Kernel) (L s : ℕ → ℝ), UnitLaw k ∧
    (∀ t, 0 < L t) ∧ Tendsto L atTop atTop ∧
    ∀ᶠ t : ℕ in atTop, ∀ x y : ℝ, quadratic μ Z t x y = k (L t)⁻¹ ((x-y-s t)*(L t)⁻¹)

omit [IsProbabilityMeasure μ] in
/-- KPZ scaling with a fixed change of units and any drift is one
case of the moving-frame test. -/
theorem growth_of_kpz {k : Kernel} {L : ℝ} (w : ℝ) (hL : 0 < L)
    (h : Stationary μ Z 1) (hg : GaussianSnapshot μ Z) (hc : HeightControl μ Z)
    (hu : UnitLaw k)
    (hp : ∀ t, 0 < t → ∀ x y : ℝ, quadratic μ Z t x y =
      k (L*t^(2/3:ℝ))⁻¹ ((x-y-w*t)*(L*t^(2/3:ℝ))⁻¹)) :
    GrowthMode μ Z := by
  let a := fun t : ℕ => if t = 0 then 1 else L*(t:ℝ)^(2/3:ℝ)
  refine ⟨h,hg,hc,k,a,(fun t => w*t),hu,?_,?_,?_⟩
  · intro t
    unfold a
    split
    · exact zero_lt_one
    · rename_i ht
      have he : 0 < (t:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht
      positivity
  · have ht := (tendsto_rpow_atTop (by norm_num : 0 < (2/3:ℝ))).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    refine (ht.const_mul_atTop hL).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
    simp only [a,ite_eq_right ht.ne',Function.comp_apply]
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht x y
    simpa only [a,ite_eq_right ht.ne'] using hp t (by exact_mod_cast ht) x y

namespace GrowthMode

variable (h : GrowthMode μ Z)
include h

def squareCov (h : GrowthMode μ Z) (t M : ℕ) : ℝ :=
  let W (s : ℕ) := (h.stationary.white s (by positivity)).triple
  ⟪pulse (W t).Q M,pulse (W 0).Q M⟫

theorem square_small : UpperZero (fun t N => |h.squareCov t N|) := by
  obtain ⟨k,L,s,hu,hp,hg,he⟩ := h.scale
  let W := fun t : ℕ => (h.stationary.white t (by positivity)).triple
  refine hu.pulse_small hp hg s (V:=fun t => (W t).Q) (W:=fun _ => (W 0).Q)
    (fun _ => (W _).second) (fun _ => (W 0).second) ?_
  filter_upwards [he] with t ht x y
  simpa only [W,WhiteNoise.triple,Nat.cast_zero,inner_cast,Function.comp_apply,
    quadratic,NNReal.coe_one] using ht x y

theorem averaged_square_small : UpperZero (lagAverage h.squareCov) := by
  have hq : UpperZero h.squareCov := by
    intro ε hε
    filter_upwards [h.square_small ε hε] with t ht
    exact ht.mono fun N hN => le_of_abs_le hN
  refine hq.average (M:=budget ((1:ℝ≥0):ℝ)) fun t N => le_of_abs_le ?_
  exact pulse_bound ((h.stationary.white t (by positivity)).triple.second)
    ((h.stationary.white ((0:ℕ):ℝ) (by positivity)).triple.second) N

theorem upper : UpperZero (spatial (statistic μ (change Z))) := by
  let W := fun t : ℕ => (h.stationary.white t (by positivity)).triple
  have hq : UpperZero (fun t N => |⟪pulse (W t).Q N,pulse (W 0).Q N⟫|) := h.square_small
  intro ε hε
  filter_upwards [hq (ε/18) (by positivity),eventually_gt_atTop 0] with t ht hp'
  have ht' : 0 < (t:ℝ) := by exact_mod_cast hp'
  obtain ⟨hl,hr⟩ := h.height.mixed h.stationary h.gaussian ht'
  have ha : Components (statistic μ (change Z) t) (W t) (W 0) := by
    simp only [W,Nat.cast_zero]
    exact (h.stationary.white t ht'.le).components (h.stationary.white _ le_rfl)
      fun x y => same_cumulant (h.stationary.translate t ht' x y)
  filter_upwards [ht,hl.eventually (lt_mem_nhds (show -ε/12 < 0 by linarith)),
    hr.eventually (lt_mem_nhds (show -ε/12 < 0 by linarith))] with N hN hN' hN''
  rw [spatial,ite_eq_right hp'.ne',ha.grid_eq]
  have hu := squareGrid_nonneg (W t).Z (W 0).Z N
  simp only [W,Nat.cast_zero] at hN hu ⊢
  linarith only [le_of_abs_le hN,hN',hN'',hu]

theorem nonpositive : UpperZero (sumTest (statistic μ (change Z))) :=
  h.upper.average h.stationary.spatial_upper

end GrowthMode

variable {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {ι : Type*} {Y : ι → Process Ω'} {α : ι → ℝ}
    {b : ℝ}

omit [IsProbabilityMeasure μ] in
theorem sum_excludes [Countable ι] (h : LowerGrid b (sumTest (statistic μ (change Z))))
    (hb : 0 < b) (hα : Summable fun i => α i^2) (hy : ∀ i, GrowthMode ν (Y i)) :
    ¬ IndependentSum ν Y α μ (change Z) := by
  intro he
  exact h.not_upper hb (he.nonpositive hα (fun i => (hy i).stationary) (fun i => (hy i).upper))

omit [IsProbabilityMeasure μ] in
theorem sum_excludes_finite [Fintype ι] (h : LowerGrid b (sumTest (statistic μ (change Z))))
    (hb : 0 < b) (hy : ∀ i, GrowthMode ν (Y i))
    (hi : ∀ t x : ℝ, 0 < t → iIndepFun (fun i => change (Y i) t x) ν) (α : ι → ℝ) :
    ¬ ∀ t x : ℝ, 0 < t → IdentDistrib (modeSum α Y t x univ) (change Z t x) ν μ :=
  fun he => sum_excludes h hb (hasSum_fintype fun i => α i^2).summable hy
    (IndependentSum.of_finite hi he)

theorem exchange_sum_excludes {d a : ℕ} (ha : 1 ≤ a) (had : a < d)
    (h : StationaryBlock μ Z 1) {f : ℝ → ℝ} (hm : Measurable f) (hi : Integrable f)
    (hn : (∫ y, f y) = 1)
    (he : ∀ t, 0 < t → ∀ x, spin μ Z t x = ∫ y, f y * spin μ Z 0 (x-t^(2/3:ℝ)*y))
    (hc : ∀ t, 0 ≤ t → ∃ C : ℝ, ∀ n : ℕ,
      ‖h.evolution t (∑ i ∈ range n,h.static.triple.Z i) -
        h.evolution 0 (∑ i ∈ range n,h.static.triple.Z i)‖ ≤ C)
    (L : ℕ → Lp ℝ 2 μ)
    (hL : ∀ i j : ℕ, ⟪L i,L j⟫ = if i=j then exchangeSigma d a^2 else 0)
    (hp : ∀ i j : ℕ, ⟪h.static.triple.Q i,L j⟫ = if i=j then exchangeOverlap d a 1 0 1 else 0)
    (ht : ∀ t, 0 ≤ t → ∃ C : ℝ, ∀ n : ℕ,
      ‖h.evolution t (∑ i ∈ range n,L i) - ∑ i ∈ range n,L i‖ ≤ C)
    [Countable ι] (hα : Summable fun i => α i^2) (hy : ∀ i, GrowthMode ν (Y i)) :
    ¬ IndependentSum ν Y α μ (change Z) :=
  sum_excludes (exchange_sum_lower ha had h hm hi hn he hc L hL hp ht)
    (exchangeFloor_pos ha had) hα hy

end Kpz.ModeExclusion
