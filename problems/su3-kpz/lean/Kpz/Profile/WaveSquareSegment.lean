module

public import Kpz.Profile.WaveSquareRanks
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The two Gaussian nets on a quotient

For each direction of a half-net the logarithmic stretch with its
deterministic drift removed is Gaussian. The same is true for the
inverse adjoint, with a slightly different drift. Taking the moment
order close to sixteen times the rank width absorbs the cost of both
nets before we restrict to the moment order needed for the product.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace Kpz.Profile.UniformColour.Certificate.Square

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m k u r : ℕ} {w : ℝ} {t : ℝ≥0} {g Z : Ω → ℝ}

private lemma gaussian (hz : HasLaw Z (gaussianReal 0 t) μ)
    (hu : 0 < u) (ht : (t:ℝ)*u ≤ 1) :
    Control μ u (fun x => exp (Z x)) (exp 0.5) := by
  have hm := mgf_gaussianReal hz (u:ℝ)
  have hi : Integrable (fun x => exp (u*Z x)) μ := by
    rw [← mgf_pos_iff,hm]
    exact exp_pos _
  have he : (fun x => ‖exp (Z x)‖^u) = (fun x => exp (u*Z x)) := by
    ext x
    rw [Real.norm_of_nonneg (exp_pos _).le,exp_nat_mul]
  refine Control.of_power hu (exp_pos _).le hz.aemeasurable.exp.aestronglyMeasurable
    (he.symm ▸ hi) ?_
  rw [show (∫ x, ‖exp (Z x)‖^u ∂μ) = mgf Z μ u from congrArg (integral μ) he,
    hm,← exp_nat_mul,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) u)]

private lemma net_cost (s : RankScale m k w) (hr : (r:ℝ) ≤ 3.01*w)
    (hu : 15*w ≤ u) :
    (Fintype.card (Bool × Fin (5^(2*r))):ℝ) ≤ exp 0.7 ^ u := by
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,← exp_nat_mul]
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity),log_pow,log_exp]
  have hl : log 2 ≤ 0.7 := by linarith only [Real.log_two_lt_d9]
  have h₅ : log 5 ≤ 1.65 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/2^2)
    rw [Real.log_div (by norm_num) (by norm_num),log_pow,Nat.cast_ofNat] at h
    linarith only [h,hl]
  push_cast
  linarith only [hl,mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg (α:=ℝ) r),
    hr,hu,s.width]

/-- The time parameter is divided by the ambient dimension. The two
net indices keep the forward and inverse-adjoint stretches separate.
A zero time parameter is allowed. -/
structure Segment (μ : Measure Ω) (w : ℝ) (g : Ω → ℝ) : Prop where
  measurable : AEStronglyMeasurable g μ
  test : ∃ (r : ℕ) (t : ℝ≥0) (Z : Bool × Fin (5^(2*r)) → Ω → ℝ),
    (r:ℝ) ≤ 3.01*w ∧ (t:ℝ)*(16*w) ≤ 1 ∧
    (∀ i, HasLaw (Z i) (gaussianReal 0 t) μ) ∧
    ∀ᵐ x ∂μ, ∃ i, ‖g x‖ ≤ exp (log 2 + 2*r*(t:ℝ) + Z i x)

theorem Segment.control (s : RankScale m k w) (h : Segment μ w g) :
    Control μ (16*k) g (exp 2.3) := by
  obtain ⟨r,t,Z,hr,ht,hz,he⟩ := h.test
  let u := ⌊16*w⌋₊
  have hw := s.width_pos
  have hu : 15*w ≤ u := by
    change 15*w ≤ (⌊16*w⌋₊:ℝ)
    linarith only [s.width,Nat.lt_floor_add_one (16*w)]
  have hu' : (u:ℝ) ≤ 16*w := Nat.floor_le (by positivity)
  have hk : 16*k ≤ u := by
    have hb : 16*(k:ℝ) ≤ u := by linarith only [s.plenty,hu,Nat.cast_nonneg (α:=ℝ) k]
    exact_mod_cast hb
  have hp : 0 < u := by have := s.pos; omega
  have hd : 2*r*(t:ℝ) ≤ 0.38 := by
    linarith only [ht,mul_le_mul_of_nonneg_right hr t.coe_nonneg]
  have hc : log 2 + 2*r*(t:ℝ) ≤ 1.08 := by linarith only [hd,Real.log_two_lt_d9]
  let F i x := exp 1.08 * exp (Z i x)
  have hF i : Control μ u (F i) (exp 1.08 * exp 0.5) :=
    (gaussian (hz i) hp ((mul_le_mul_of_nonneg_left hu' t.coe_nonneg).trans ht)).scale
      (exp_pos _).le
  refine Control.restrict (Control.of_choice hp hF h.measurable ?_ (exp_pos 2.3).le ?_) hk
  · filter_upwards [he] with x hx
    obtain ⟨i,hi⟩ := hx
    refine ⟨i,hi.trans ?_⟩
    unfold F
    rw [← exp_add,Real.norm_of_nonneg (exp_pos _).le,exp_le_exp]
    exact add_le_add_left hc _
  apply le_trans (mul_le_mul_of_nonneg_right (net_cost s hr hu) (by positivity))
  rw [← mul_pow,← exp_add,← exp_add]
  exact pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr (by norm_num)) _

end Kpz.Profile.UniformColour.Certificate.Square
