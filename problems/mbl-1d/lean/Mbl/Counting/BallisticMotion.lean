module

public import Mbl.Counting.BallisticCurrent
public import Mbl.Counting.BallisticTwist

/-!
# A nondecaying current forces motion at scale one over square root time

Pairing the transfer with an extensive observable controls its second
moment from below. The fourth moment of either marginal prevents the
entire lower bound from being carried by very rare large transfers.
At a small enough fixed multiple of inverse square root time these
bounds give a strictly positive displacement of the twist.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.Ballistic

open Matrix Finset MeasureTheory Mbl.TraceBasis Mbl.Memory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

open Filter
open scoped Topology

variable (X : QuasimodeBox) {s c δ C D κ u v : ℝ}

theorem lower_of_moments (hs : 0 < s) (hv : v*s ≤ transferMoment X s 2)
    (hf : hsSq ((centered X u)^2) ≤ D*s^2) (κ : ℝ) :
    κ^2*v - 4*κ^4*D/3 ≤ motion X s (κ/√s) := by
  have h₁ : κ^2*v ≤ (κ/√s)^2*transferMoment X s 2 := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hv (sq_nonneg _))
    rw [div_pow,Real.sq_sqrt hs.le]
    field_simp
  have h₂ : (κ/√s)^4*transferMoment X s 4 / 12 ≤ 4*κ^4*D/3 := by
    have hb := (fourth_upper X s u).trans (mul_le_mul_of_nonneg_left hf (by norm_num))
    refine le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (by positivity)) (by norm_num)) (le_of_eq ?_)
    rw [div_pow,show (√s)^4 = s^2 by
      rw [show (4:ℕ) = 2*2 by norm_num,pow_mul,Real.sq_sqrt hs.le]]
    field_simp
    ring
  exact (sub_le_sub h₁ h₂).trans (motion_lower X s _)

theorem lower_of_variance (hs : 0 < s) (hv : v*s ≤ variance X.P X.m X.H s)
    (hf : hsSq ((centered X u)^2) ≤ D*s^2) (hκ : 8*κ^2*D ≤ 3*v) :
    κ^2*v/2 ≤ motion X s (κ/√s) := by
  rw [← transfer_variance] at hv
  refine le_trans ?_ (lower_of_moments X hs hv hf κ)
  linarith only [mul_le_mul_of_nonneg_left hκ (sq_nonneg κ)]

variable {J : Matrix X.K X.K ℂ}

/-- The finite-volume estimate with a quantitative error in the
pairing against the current at the cut. -/
theorem lower_of_current (hs : 0 < s) (hc : 0 ≤ c) (hC : 0 < C) (hJ : hsSq J ≤ C*s)
    (h : ∀ t ∈ Set.Icc 0 s, |tracePair J (orbit X.H (flux X.H (charge X.P X.m)) t) -
        tracePair J (flux X.H (charge X.P X.m))| ≤ δ)
    (h₀ : c+δ ≤ |tracePair J (flux X.H (charge X.P X.m))|)
    (hf : hsSq ((centered X u)^2) ≤ D*s^2) (hκ : 8*κ^2*D ≤ 3*(c^2/C)) :
    κ^2*(c^2/C)/2 ≤ motion X s (κ/√s) :=
  lower_of_variance X hs (variance_lower X.hH X.hp X.m hs hc hC hJ h h₀) hf hκ

/-- It suffices to bound the pairing of the evolved end terms with
the current at the cut, with an error small compared to inverse time. -/
theorem lower_of_boundary (hs : 0 < s) (hc : 0 ≤ c) (hC : 0 < C) (hJ : hsSq J ≤ C*s)
    (hδ : 0 ≤ δ)
    (h : ∀ t ∈ Set.Icc (-s) 0,
      |tracePair (flux X.H (charge X.P X.m)) (orbit X.H (flux X.H J) t)| ≤ δ)
    (h₀ : c+δ*s ≤ |tracePair J (flux X.H (charge X.P X.m))|)
    (hf : hsSq ((centered X u)^2) ≤ D*s^2) (hκ : 8*κ^2*D ≤ 3*(c^2/C)) :
    κ^2*(c^2/C)/2 ≤ motion X s (κ/√s) :=
  lower_of_variance X hs (boundary_variance X.hH X.hp X.m hs hc hC hJ hδ h h₀) hf hκ

/-- A finite-volume motion bound survives convergence of the transfer
characteristics, with no operator-norm convergence hypothesis. -/
theorem limit_lower (Y : ℝ → QuasimodeBox) (ν : ℝ → Measure ℝ)
    {d : ℝ} (hd : 0 < d)
    (h : ∀ᶠ s : ℝ in atTop, d ≤ motion (Y s) s (κ/√s))
    (he : Tendsto (fun s : ℝ =>
      charFun ((Y s).law s : Measure ℝ) (-(κ/√s)) - charFun (ν s) (-(κ/√s)))
      atTop (𝓝 0)) :
    ∀ᶠ s : ℝ in atTop, d/2 ≤ 2*(1-(charFun (ν s) (-(κ/√s))).re) := by
  have ht := Complex.continuous_re.continuousAt.tendsto.comp he
  have hε : (0 : ℂ).re > -(d/4) := by simp; positivity
  filter_upwards [h,ht.eventually_const_lt hε] with s hs hδ
  rw [motion_eq] at hs
  simp only [Function.comp_apply,Complex.sub_re] at hδ
  linarith

/-- A volume chosen separately at each time may grow with that time.
The moment and overlap constants must remain uniform, while the
end-term error times the duration tends to zero. -/
theorem line_motion (Y : ℝ → QuasimodeBox) (ν : ℝ → Measure ℝ)
    (A : ∀ s, Matrix (Y s).K (Y s).K ℂ) (u ε : ℝ → ℝ)
    (hc : 0 < c) (hC : 0 < C) (hD : 0 < D)
    (hJ : ∀ᶠ s in atTop, hsSq (A s) ≤ C*s)
    (hf : ∀ᶠ s in atTop, hsSq ((centered (Y s) (u s))^2) ≤ D*s^2)
    (h₀ : ∀ᶠ s in atTop, c ≤ |tracePair (A s)
      (flux (Y s).H (charge (Y s).P (Y s).m))|)
    (hε : Tendsto (fun s => ε s*s) atTop (𝓝 0))
    (he : ∀ᶠ s in atTop, ∀ t ∈ Set.Icc (-s) 0,
      |tracePair (flux (Y s).H (charge (Y s).P (Y s).m))
        (orbit (Y s).H (flux (Y s).H (A s)) t)| ≤ ε s)
    (hl : ∀ k : ℝ, 0 < k → Tendsto (fun s : ℝ =>
      charFun ((Y s).law s : Measure ℝ) (-(k/√s)) - charFun (ν s) (-(k/√s)))
      atTop (𝓝 0)) :
    ∃ k d : ℝ, 0 < k ∧ 0 < d ∧
      ∀ᶠ s : ℝ in atTop, d ≤ 2*(1-(charFun (ν s) (-(k/√s))).re) := by
  let v := (c/2)^2/C
  have hv : 0 < v := by unfold v; positivity
  let k := √(3*v/(8*D))
  have hk : 0 < k := by unfold k; positivity
  have hκ : 8*k^2*D ≤ 3*v := by
    unfold k
    rw [Real.sq_sqrt (by positivity)]
    exact le_of_eq (by field_simp)
  have hd : 0 < k^2*v/2 := by positivity
  refine ⟨k,_,hk,half_pos hd,limit_lower Y ν hd ?_ (hl k hk)⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),hJ,hf,h₀,hε.eventually_lt_const (half_pos hc),he]
    with s hs hj hf' h₀' hε' he'
  have hn : 0 ≤ ε s := (abs_nonneg _).trans (he' 0 ⟨neg_nonpos.mpr hs.le,le_rfl⟩)
  exact lower_of_boundary (Y s) hs (half_pos hc).le hC hj hn he'
    ((show c/2+ε s*s ≤ c by linarith).trans h₀') hf' hκ

end Mbl.Counting.Ballistic
