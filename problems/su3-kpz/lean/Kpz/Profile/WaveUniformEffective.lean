module

public import Kpz.Profile.WaveUniformThree
public import Kpz.Profile.WaveUniformAnchor
public import Kpz.Profile.WaveUniformTrace
public import Kpz.Profile.WaveSquareEstimate

/-!
# Uniform comparison at an explicit number of colours

For each reference dimension, three rectangular measurements are
shared by every larger dimension. The same estimate then holds at
infinite colour. Its proof requires only qualitative convergence of
the limiting rectangular measurements as the step tends to zero.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate

variable {S : ℕ → Type*} [∀ d, MeasurableSpace (S d)]

/-- Analytic inputs on the cut measures and the finite-length
covariances. The arguments of Z are the step and spatial offset. -/
structure Effective (D : ∀ d, Cut (S d)) (Z : ℝ → ℝ → ℝ) : Prop where
  finite : ∀ m : ℕ, Large m → (D m).Finite
  clock : ∀ m : ℕ, Large m → Clock.FirstStep (D m) m
  short : ∀ m : ℕ, Large m → Segment.IntermediateLaw (D m) m
  measurable : ∀ m : ℕ, Large m → ∀ t, Measurable ((D m).p t)
  scale : ∀ m : ℕ, Large m → ScaleLaw (D m)
  cost : ∀ m : ℕ, Large m → Clock.UnitCost (D m)
  disk : ∀ m : ℕ, Large m → Angular.CutLaw (D m) m
  square : Square D Z

variable {D : ∀ d, Cut (S d)} {Z : ℝ → ℝ → ℝ} {d n : ℕ} {x v e : ℝ}

lemma threeHeights_limit (hz : Tendsto (fun u => Z u x) (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun n : ℕ => threeHeights Z (longStep n) x) atTop (𝓝 v) := by
  have h₀ : Tendsto (fun n : ℕ => longStep n) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/27)).comp tendsto_natCast_atTop_atTop
  have hs (c : ℝ) (hc : 0 < c) : Tendsto (fun n : ℕ => Z (longStep n*c) x) atTop (𝓝 v) := by
    apply hz.comp (f:=fun n : ℕ => longStep n*c)
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa only [zero_mul] using h₀.mul_const c,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    change 0 < longStep n*c
    unfold longStep
    positivity
  have h := (((hs 1 zero_lt_one).const_mul 3).sub ((hs (√2) (by positivity)).const_mul 3)).add
    (hs (√3) (by positivity))
  simpa only [threeHeights,mul_one,sub_self,zero_add] using h

namespace Effective

variable (h : Effective D Z)
include h

open Clock Angular

theorem eventually_control : ∀ᶠ n : ℕ in atTop, Segment.CellControl (D n) n := by
  have hv : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (10^(250:ℕ):ℕ),hv.eventually (eventually_ge_atTop 320000)]
    with n hn hn'
  have hd : Large n := Threshold.of_nat hn
  exact Segment.eventually_control (h.measurable n hd) (h.scale n hd) (h.cost n hd) hd.positive hn'

private lemma test_square (hd : Large d) (hn : d ≤ n) (hx : x ∈ Icc (0:ℝ) 5)
    (he : (e = 0.0001 ∧ x ≤ 1.8) ∨ (e = 0.02 ∧ Wide (d:ℝ))) (b : ℝ) :
    |lpNorm (1-centre (D n) b (longStep d) x) 2 (D n).ν^2 - Z (longStep d) x| ≤ 1 := by
  have hg := hd.mono (Nat.cast_le.mpr hn)
  have ht := hd.shift_range
  rw [← rectangle_eq (h.measurable n hg) (h.scale n hg) (h.cost n hg) b ht.1 hx.1
    (by linarith only [ht.2,mul_le_mul_of_nonneg_right hx.2 ht.1.le])]
  refine (h.square.estimate (h.measurable n hg) (h.scale n hg) (h.cost n hg) hd hn hx he
    ⟨le_rfl,le_mul_of_one_le_right ht.1.le three.1⟩).trans ?_
  have hw : e ≤ 1 := by rcases he with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  exact (mul_le_of_le_one_left (by positivity) hw).trans
    (Real.rpow_le_one_of_one_le_of_nonpos hd.one (by norm_num))

private lemma test_middle (hd : Large d) (hn : d ≤ n) (hx : x ∈ Icc (0:ℝ) 5) (b : ℝ) :
    |lpNorm (1-centre (D n) b (longStep d) x) 2 (D n).ν -
      lpNorm (1-centre (D n) b (middleStep n) x) 2 (D n).ν| ≤ 1 := by
  have hu : (d:ℝ) ≤ n := Nat.cast_le.mpr hn
  have hg := hd.mono hu
  exact (((h.disk n hg).disk hg).estimate hg).to_middle (h.measurable n hg) (h.scale n hg)
    (h.cost n hg) hg hx b ((steps hd hu).1.trans (steps hd hu).2) hd.shift_range.2

/-- To bound a reference phase at a fixed colour, first measure its rectangle
at an arbitrarily high colour. There the same angular estimate connects it
to a shrinking rectangle whose limit is already bounded. Only after this
comparison do we need the small increments on the grid. -/
theorem control (hd : Large d) (hx : x ∈ Icc (0:ℝ) 5)
    (he : (e = 0.0001 ∧ x ≤ 1.8) ∨ (e = 0.02 ∧ Wide (d:ℝ)))
    (hz : Tendsto (fun u => Z u x) (𝓝[>] 0) (𝓝 v)) (hv : v ≤ 6.245) :
    Segment.CellControl (D d) d := by
  have ht : Tendsto (fun n : ℕ => longStep n) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/27)).comp tendsto_natCast_atTop_atTop,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    change 0 < longStep n
    unfold longStep
    positivity
  obtain ⟨n,hn,hnd,hz'⟩ := ((eventually_ge_atTop (10^(400:ℕ):ℕ)).and
    ((eventually_ge_atTop d).and ((hz.comp ht).eventually (gt_mem_nhds
      (by linarith : v < 7))))).exists
  have hw : Wide n := Threshold.of_nat hn
  have hg : Large n := hw.weaken (by decide)
  have h₁ := h.test_square hg le_rfl hx (Or.inr ⟨rfl,hw⟩ : (0.02 = (0.0001:ℝ) ∧ x ≤ 1.8) ∨ _) 0
  change Z (longStep n) x < 7 at hz'
  have h₂ : lpNorm (1-centre (D n) 0 (longStep n) x) 2 (D n).ν ≤ 3 :=
    le_of_sq_le_sq (by linarith only [hz',(abs_le.mp h₁).2]) (by norm_num)
  have h₃ := (abs_le.mp (h.test_middle hg le_rfl hx 0)).1
  have h₄ := (abs_le.mp (h.test_middle hd hnd hx 0)).2
  have h₅ := (abs_le.mp (h.test_square hd hnd hx he 0)).1
  have h₆ : Z (longStep d) x ≤ 26 := by
    have hu : lpNorm (1-centre (D n) 0 (longStep d) x) 2 (D n).ν ≤ 5 := by
      linarith only [h₂,h₃,h₄]
    linarith only [h₅,pow_le_pow_left₀ lpNorm_nonneg hu 2]
  intro b
  have h₇ : lpNorm (1-centre (D d) b (longStep d) x) 2 (D d).ν ≤ 6 :=
    le_of_sq_le_sq (by linarith only [h₆,(abs_le.mp (h.test_square hd le_rfl hx he b)).2])
      (by norm_num)
  have h₈ := (abs_le.mp (h.test_middle hd le_rfl hx b)).1
  have hh := steps hd le_rfl
  have h₉ := (((h.disk d hd).disk hd).estimate hd).to_middle (h.measurable d hd)
    (h.scale d hd) (h.cost d hd) hd hx b (hh.1.trans (hh.2.trans hd.shift_range.2)) le_rfl
  have h₁₀ := Angular.position_cost (h.measurable d hd) (h.scale d hd) (h.cost d hd)
    hx b (by norm_num : (0:ℝ) < 1/10^9) le_rfl
  have hl := Real.log_le_log hd.positive (show (d:ℝ) ≤ 2*d by linarith only [hd.positive])
  linarith only [hd.log_bound,hl,h₇,h₈,(abs_le.mp h₉).2,h₁₀]

theorem transfer (hd : Large d) (hn : d ≤ n) (hcell : Segment.CellControl (D n) n) (hx : x ∈ Icc (0:ℝ) 5)
    (he : (e = 0.0001 ∧ x ≤ 1.8) ∨ (e = 0.02 ∧ Wide (d:ℝ))) :
    |(D n).limitNorm x ^ 2-threeHeights Z (longStep d) x| ≤
      Price.height d e + 2*Price.phase d*√((D n).limitNorm x ^ 2+Price.clock d)+
        Price.phase d^2 := by
  have hn' : (d:ℝ) ≤ n := Nat.cast_le.mpr hn
  have hg := hd.mono hn'
  exact comparison (h.measurable n hg) (h.finite n hg) (h.clock n hg)
    (h.scale n hg) (h.cost n hg) (h.short n hg) hcell (((h.disk n hg).disk hg).estimate hg) hd hn' hx
    (fun _ hu => h.square.estimate (h.measurable n hg) (h.scale n hg) (h.cost n hg) hd hn hx he hu)

/-- The qualitative limit follows by using the measurements at the
dimension itself. No convergence rate is assumed for Z. -/
theorem limit (hx : x ∈ Icc (0:ℝ) 5) (hz : Tendsto (fun u => Z u x) (𝓝[>] 0) (𝓝 v))
    (hu : v ≤ 6.245) : Tendsto (fun n : ℕ => (D n).limitNorm x ^ 2) atTop (𝓝 v) := by
  have ht := threeHeights_limit hz
  have hr : Tendsto (fun n : ℕ => radius n) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/64)).comp tendsto_natCast_atTop_atTop
  refine ht.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hr)
  filter_upwards [eventually_ge_atTop (10^(400:ℕ):ℕ),h.eventually_control,ht.eventually
    (gt_mem_nhds (by linarith only [hu] : v < 7))] with n hn hcell hn'
  have hd : Wide n := Threshold.of_nat hn
  have hg : Large n := hd.weaken (by decide)
  rw [Real.dist_eq,abs_sub_comm]
  exact (Price.along hg (by norm_num : (0:ℝ) ≤ 0.02)
    ((Price.wide hd).trans (hd.radius_bound.trans (by norm_num))) (sq_nonneg _) hn'.le
    (h.transfer hg le_rfl hcell hx (.inr ⟨rfl,hd⟩))).trans (Price.wide hd)

theorem compare (hd : Large d) (hx : x ∈ Icc (0:ℝ) 5)
    (he : (e = 0.0001 ∧ x ≤ 1.8) ∨ (e = 0.02 ∧ Wide (d:ℝ)))
    (hz : Tendsto (fun u => Z u x) (𝓝[>] 0) (𝓝 v)) (hv : 0 ≤ v) (hu : v ≤ 3.045 ∨ (e = 0.02 ∧ v ≤ 6.245)) :
    |(D d).limitNorm x^2-v| ≤ Price.total d e := by
  have hh : 0 ≤ e ∧ Price.total d e ≤ 0.00155 := by
    rcases he with ⟨rfl,_⟩|⟨rfl,hw⟩
    · exact ⟨by norm_num,Price.small hd⟩
    · exact ⟨by norm_num,(Price.wide hw).trans (hw.radius_bound.trans (by norm_num))⟩
  have hub : v ≤ 6.245 := by rcases hu with hu|⟨_,hu⟩ <;> linarith only [hu]
  refine Price.collapse hd hh.1 hh.2 (sq_nonneg _) hv hu
    (h.transfer hd le_rfl (h.control hd hx he hz hub) hx he) ?_
  have ht := h.limit hx hz hub
  refine le_of_tendsto_of_tendsto ((ht.sub_const _).abs)
    ((((ht.add_const _).sqrt.const_mul _).const_add _).add_const _) ?_
  filter_upwards [eventually_ge_atTop d,h.eventually_control] with n hn hcell
  exact h.transfer hd hn hcell hx he

/-- At the lower threshold the estimate on a short interval is
sufficient to test every possible dilation. -/
theorem root (hd : Large d) (hx : x ∈ Icc (0:ℝ) 1.8)
    (hz : Tendsto (fun u => Z u x) (𝓝[>] 0) (𝓝 v)) (hv : 0 ≤ v) (hu : v ≤ 3.045) :
    |(D d).limitNorm x^2-v| ≤ 0.00155 :=
  (h.compare hd ⟨hx.1,by linarith only [hx.2]⟩ (.inl ⟨rfl,hx.2⟩) hz hv (.inl hu)).trans
    (Price.small hd)

/-- A longer interval of spatial offsets and a power bound are
available above the second threshold. -/
theorem wide (hd : Wide d) (hx : x ∈ Icc (0:ℝ) 5)
    (hz : Tendsto (fun u => Z u x) (𝓝[>] 0) (𝓝 v)) (hv : 0 ≤ v) (hu : v ≤ 6.245) :
    |(D d).limitNorm x^2-v| ≤ radius d :=
  (h.compare (hd.weaken (by decide)) hx (.inr ⟨rfl,hd⟩) hz hv (.inr ⟨rfl,hu⟩)).trans (Price.wide hd)

end Effective

end Kpz.Profile.UniformColour.Certificate
