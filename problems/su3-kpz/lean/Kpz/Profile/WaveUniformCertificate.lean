import Kpz.Profile.WaveUniformArithmetic
import Kpz.Profile.WaveUniformInterval

/-!
# Excluding all fitted widths at a specified colour

Only three point evaluations of the physical variance are required.
The normalized covariance bounds for the two comparison densities
and the approximation error of the exchange model are separate
inputs. The conclusion is a uniform discrepancy on a fixed bounded
frequency interval.
-/

noncomputable section

open Real Set Filter MeasureTheory FourierTransform
open scoped Topology ENNReal

namespace Kpz.Profile.UniformColour

open Painleve

open Kpz.Setting Kpz.Transport Matrix

namespace Certificate

/-- Bounds on the two spatial covariances, in their own units. -/
structure Values (f w : ℝ → ℝ) (A K : ℝ) : Prop where
  colour : potential f 1 0 = A
  stationary : potential w 1 0 = K
  lower : 1 ≤ A
  upper : A ≤ 1.245
  positive : 0 < K
  colour_upper : (potential f 1 (7*A/5) - 7*A/5) / A ≤ 0.157275766
  stationary_lower : 0.159887609 ≤ (potential w 1 (7*K/5) - 7*K/5) / K
  stationary_upper : (potential w 1 (4*K) - 4*K) / K ≤ 0.000144

variable {f w g : ℝ → ℝ} {A K : ℝ}

def width (A K : ℝ) := ratio * A / K

lemma Values.width_pos (h : Values f w A K) : 0 < width A K := by
  have hp := zero_lt_one.trans_le h.lower
  have hk := h.positive
  unfold width ratio
  positivity

lemma Values.stationary_points (h : Values f w A K) :
    potential w (width A K) 0 = ratio * A ∧
    first A + 0.159887609*ratio*A ≤ potential w (width A K) (first A) ∧
    potential w (width A K) (second A) ≤ second A + 0.000144*ratio*A := by
  have hk := h.positive
  have hp := h.width_pos.le
  have h₀ : width A K * K = ratio * A := div_mul_cancel₀ _ hk.ne'
  have h₁ : width A K * (7*K/5) = first A := by
    unfold first
    linear_combination (7/5) * h₀
  have h₂ : width A K * (4*K) = second A := by
    unfold second
    linear_combination 4 * h₀
  constructor
  · have hz := potential_scale w hp 0
    rwa [mul_zero, h.stationary, h₀] at hz
  constructor
  · have hh := mul_le_mul_of_nonneg_left ((le_div_iff₀ hk).mp h.stationary_lower) hp
    rw [← h₁, potential_scale w hp]
    linarith only [hh,h₀]
  have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hk).mp h.stationary_upper) hp
  rw [← h₂, potential_scale w hp]
  linarith only [hh,h₀]

lemma Values.colour_points (h : Values f w A K) (hF : Shape f) (hf : ∀ y, 0 ≤ f y)
    (he : ∀ x ∈ ({0, first A, second A} : Set ℝ),
      |Step.variance g x - potential f 1 x| ≤ 1/1000000) :
    |Step.variance g 0 - A| ≤ 1/1000000 ∧
    Step.variance g (first A) ≤ first A + 0.157275766*A + 1/1000000 ∧
    second A - 1/1000000 ≤ Step.variance g (second A) := by
  have ha := zero_lt_one.trans_le h.lower
  have hm := integrable_of_height (h.colour.symm ▸ ha : 0 < potential f 1 0)
  have hp := (points h.lower h.upper)
  refine ⟨by rw [← h.colour]; exact he _ (by simp), ?_, ?_⟩
  · have hl := hF.potential_lipschitz hf hm 1 (first A) (7*A/5)
    rw [abs_of_nonneg (sub_nonneg.mpr hp.2.2)] at hl
    linarith only [(abs_le.mp (he (first A) (by simp))).2, (abs_le.mp hl).2,
      (div_le_iff₀ ha).mp h.colour_upper]
  · linarith only [(abs_le.mp (he (second A) (by simp))).1,
      (le_abs_self _).trans (hF.potential_ge hf hm (second A))]

theorem Values.reject (h : Values f w A K) (hF : Shape f) (hf : ∀ y, 0 ≤ f y)
    (hW : Shape w) (hw : ∀ y, 0 ≤ w y)
    (hg : Quotient g) (hb : ∀ p, |response g p| ≤ 1)
    (he : ∀ x ∈ ({0, first A, second A} : Set ℝ),
      |Step.variance g x - potential f 1 x| ≤ 1/1000000)
    {a : ℝ} (ha : 0 < a) :
    ∃ p ∈ band, margin < |response g p - cosine w (a*p)| := by
  obtain ⟨h₀,h₁,h₂⟩ := h.colour_points hF hf he
  obtain ⟨h₃,h₄,h₅⟩ := h.stationary_points
  obtain ⟨hx,hy⟩ := increments (V := Step.variance g) (W := potential w (width A K))
    h.lower h.upper h₀ h₁ h₂ h₃ h₄ h₅
  have hm := integrable_of_height (h.stationary.symm ▸ h.positive : 0 < potential w 1 0)
  have hq := hW.current_of_height hw (h.stationary.symm ▸ h.positive)
  exact hW.reject_fit hw hm hq hg hb (by norm_num) (by norm_num)
    (by unfold margin; norm_num) h.width_pos.le hx hy ha

/-- A finite-colour estimate at only three points suffices. -/
theorem Values.fourier (h : Values f w A K) (hF : Shape f) (hf : ∀ y, 0 ≤ f y)
    (hW : Shape w) (hw : ∀ y, 0 ≤ w y)
    (hg : Quotient g) (hb : ∀ p, |response g p| ≤ 1)
    (he : ∀ x ∈ ({0, first A, second A} : Set ℝ),
      |Step.variance g x - potential f 1 x| ≤ 1/1000000) :
    1/2000 < ⨅ a : Ioi (0:ℝ), ⨆ p : band, |response g p.val - cosine w (a.val*p.val)| := by
  have : Nonempty (Ioi (0:ℝ)) := ⟨⟨1,by simp⟩⟩
  refine lt_of_lt_of_le (show (1:ℝ)/2000 < margin by unfold margin; norm_num) (le_ciInf ?_)
  intro a
  obtain ⟨p,hp,hh⟩ := h.reject hF hf hW hw hg hb he a.property
  refine hh.le.trans (le_ciSup (f := fun p : band =>
    |response g p.val - cosine w (a.val*p.val)|) ?_ ⟨p,hp⟩)
  refine ⟨2, ?_⟩
  rintro _ ⟨t,rfl⟩
  exact (abs_sub _ _).trans (by linarith only [hb t, hW.cosine_bound hw (a*t.val)])


/-- When a proposed density agrees up to dilation, the discrepancy of
a fitted height at any point is bounded by the sum of the two
measurement errors. The point may depend on the height at zero. -/
theorem fitted_test {W : ℝ → ℝ} {a x ε₀ εx : ℝ}
    (h : Shape f) (hf : ∀ y, 0 ≤ f y) (hk : 0 < potential f 1 0)
    (hg : Function.Even g) (hi : Integrable g) (ha : 0 < a)
    (hr : ∀ p, response g p = cosine f (a*p)) (hw : 0 < W 0)
    (h₀ : |W 0-Step.variance g 0| ≤ ε₀)
    (hx : |W x-Step.variance g x| ≤ εx) :
    |W x - W 0 / potential f 1 0 * potential f 1 (potential f 1 0 * x / W 0)| ≤ ε₀+εx := by
  let b := W 0 / potential f 1 0
  have hb : 0 < b := div_pos hw hk
  have h₁ : potential f b 0 = W 0 := by
    rw [potential_origin f hb.le]
    unfold b
    rw [potential_origin f zero_le_one,one_mul]
    apply div_mul_cancel₀
    rw [potential_origin f zero_le_one,one_mul] at hk
    exact hk.ne'
  have h₂ : b * potential f 1 (potential f 1 0 * x / W 0) = potential f b x := by
    rw [← potential_scale f hb.le]
    congr 1
    unfold b
    field_simp
  rw [h.variance_of_response hf hg hi hr] at h₀ hx
  have hu := potential_width hf h.integrable (integrable_of_height hk) ha.le hb.le x
  rw [h₁,abs_sub_comm _ (W 0)] at hu
  rw [h₂]
  exact (abs_sub_le _ (potential f a x) _).trans ((add_le_add hx (hu.trans h₀)).trans_eq
    (add_comm _ _))

/-- A violation at one measured point excludes every positive scale. -/
theorem reject_test {W : ℝ → ℝ} {x ε : ℝ}
    (h : Shape f) (hf : ∀ y, 0 ≤ f y) (hk : 0 < potential f 1 0)
    (hg : Function.Even g) (hi : Integrable g) (hw : 0 < W 0)
    (h₀ : |W 0-Step.variance g 0| ≤ ε)
    (hx : |W x-Step.variance g x| ≤ ε)
    (ht : 2*ε < |W x - W 0 / potential f 1 0 * potential f 1 (potential f 1 0 * x / W 0)|)
    (a : ℝ) (ha : 0 < a) :
    ∃ p, response g p ≠ cosine f (a*p) := by
  by_contra! he
  exact ht.not_ge ((fitted_test h hf hk hg hi ha he hw h₀ hx).trans_eq (two_mul ε).symm)

end Certificate

end Kpz.Profile.UniformColour
