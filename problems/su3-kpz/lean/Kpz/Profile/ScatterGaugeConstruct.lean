import Kpz.Profile.ScatterGaugeMotion

/-!
# A slice of a finite Lax word

No restriction is needed on the unobserved spins. For an observed
block, an upper bound on the widths and rapidities and a quadratic
bound on its length suffice to control all its moments.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace Kpz.Profile.Gauge
open Scatter

variable {d ι κ Ω : Type} [Fintype d] [DecidableEq d] [Nonempty d] [DecidableEq ι]
  [Fintype ι] [Fintype κ] {R K ε s : ℝ}

lemma moved_small {x : RowLabel} (he : ε ≤ 1/4) (hv : |x.v| ≤ ε) (hr : x.r ≤ ε)
    (hs : s ∈ Icc (0:ℝ) 1) :
    |(moved x s).v| ≤ 4*ε ∧ (moved x s).r ≤ 2*x.r := by
  have hp := x.positive.trans_le hr
  have h : |s*x.v| ≤ ε := by
    rw [abs_mul,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans hv
  have hd : 1/2 ≤ divisor x s := by
    have h₀ : 3/4 ≤ 1+s*x.v := by linarith [(abs_le.mp h).1]
    unfold divisor
    nlinarith [sq_nonneg (s*x.r/2)]
  have hh : x.v^2+x.r^2/4 ≤ ε := by
    nlinarith [sq_abs x.v,abs_nonneg x.v,x.positive]
  constructor
  · change |(x.v+s*(x.v^2+x.r^2/4))/divisor x s| ≤ _
    rw [abs_div,abs_of_pos (divisor_pos _ _),div_le_iff₀ (divisor_pos _ _)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg hs.1 (by positivity))]
    nlinarith [mul_le_of_le_one_left (show 0 ≤ x.v^2+x.r^2/4 by positivity) hs.2]
  · exact (div_le_iff₀ (divisor_pos _ _)).mpr (by nlinarith [x.positive])

structure Small (a : ι → RowLabel) (g : κ → ι) (R K ε : ℝ) : Prop where
  radius : 1 ≤ R
  size : 8*R*ε ≤ 1
  positive : 0 < ε
  count : (∑ i, (4*(a (g i)).r/R)^2) ≤ K
  label : ∀ i, |(a (g i)).v| ≤ ε ∧ (a (g i)).r ≤ ε

variable {a : ι → RowLabel} {g : κ → ι}

lemma Small.moved_le (h : Small a g R K ε) (hs : s ∈ Icc (0:ℝ) 1) (i : κ) :
    |R * (-2*(moved (a (g i)) s).v)| ≤ 1 ∧ 2*(moved (a (g i)) s).r ≤ R*(4*(a (g i)).r/R) := by
  have hr := zero_lt_one.trans_le h.radius
  have he : ε ≤ 1/4 := by nlinarith [h.radius,h.size,h.positive]
  obtain ⟨hv,hm⟩ := moved_small he (h.label i).1 (h.label i).2 hs
  rw [abs_mul,abs_mul,abs_of_pos hr,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),
    mul_div_cancel₀ _ hr.ne']
  exact ⟨by nlinarith [h.size],by linarith⟩

variable [TopologicalSpace Ω] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ν : ι → Measure (Plane d)} [∀ i, IsProbabilityMeasure (ν i)]
  {Y : Ω → ι → Plane d} {w : ι → ℝ} {L : List ι}

/-- A deterministic word with input distributed by an independent
family of rotation-invariant plane laws. -/
def wordSlice (hν : Invariant ν) (hy : MeasurePreserving Y μ (Measure.pi ν))
    (hc : Continuous Y) (hw : CutWeights L g w) (h : Small a g R K ε) :
    Slice μ (Matrix d d ℂ) κ R K where
  X t z i := R⁻¹ • spinsAt a ν L t (Y z) (g i)
  M t z := mix w (spinsAt a ν L t (Y z))
  speed t i := -2 * (moved (a (g i)) t).v
  c := coeffs L g w
  cont := by
    have h₁ := (spinsAt_continuous a ν L).comp (continuous_fst.prodMk (hc.comp continuous_snd))
    exact continuous_pi fun i => ((continuous_apply (g i)).comp h₁).const_smul R⁻¹
  rotation := by
    have h₁ := (spinsAt_continuous a ν L).comp (continuous_fst.prodMk (hc.comp continuous_snd))
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp h₁).const_smul (w i)
  scalar := continuous_pi fun i => continuous_const.mul (moved_continuous_v _)
  coeff := hw.coeffs_le
  small t ht i := (h.moved_le ht i).1
  spins t ht := by
    have hr := zero_lt_one.trans_le h.radius
    have he := h.positive
    refine ⟨fun i => 4*(a (g i)).r/R,fun i =>
      div_nonneg (mul_nonneg (by norm_num) (a (g i)).positive.le) hr.le,
      fun i => (div_le_iff₀ hr).mpr ?_,h.count,?_⟩
    · nlinarith [h.size,h.radius,(h.label i).2]
    exact spin_law ((twist_preserving hν a hw.nodup t).comp hy) hw.injection
      (fun j => moved (a j) t) hr (fun i => (h.moved_le ht i).2)
  derivative t z i := slice_deriv a ν hν hw (zero_lt_one.trans_le h.radius) i t (Y z)

end Kpz.Profile.Gauge
