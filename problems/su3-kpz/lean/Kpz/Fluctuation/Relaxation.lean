import Kpz.Fluctuation.PrefixMoment

/-!
# Scaling of the relaxation time

If the coefficient of the spin in the gate is of inverse linear
size, its squared modulus is on the scale of the reciprocal block
length. The cumulative relaxation then has an exponential limit.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

variable {z : ℕ → ℂ} {ξ : ℂ}

structure Weak (z : ℕ → ℂ) (ξ : ℂ) : Prop where
  limit : Tendsto (fun N : ℕ => (N:ℂ) * z N) atTop (𝓝 ξ)
  nonzero : ξ ≠ 0

lemma Weak.delta (h : Weak z ξ) :
    Tendsto (fun N => ‖z N‖^2) atTop (𝓝 0) := by
  have hh := h.limit.norm.mul (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
  rw [mul_zero] at hh
  have he : Tendsto (fun N => ‖z N‖) atTop (𝓝 0) := by
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [Pi.inv_apply,norm_mul,Complex.norm_natCast,mul_comm (N:ℝ),mul_assoc,mul_inv_cancel₀
      (show (N:ℝ) ≠ 0 by positivity),mul_one]
  simpa only [zero_pow (by decide : 2 ≠ 0)] using he.pow 2

lemma Weak.small (h : Weak z ξ) : ∀ᶠ N in atTop, ‖z N‖^2 < 1 :=
  h.delta.eventually (gt_mem_nhds zero_lt_one)

lemma Weak.length (h : Weak z ξ) {b : ℝ} (hb : Tendsto (scale L) atTop (𝓝 b)) :
    Tendsto (fun N => (L N : ℝ) * ‖z N‖^2) atTop (𝓝 (b * ‖ξ‖^2)) := by
  apply (hb.mul (h.limit.norm.pow 2)).congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [scale,norm_mul,Complex.norm_natCast,mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

lemma Weak.powers (h : Weak z ξ) {b : ℝ} (hb : Tendsto (scale L) atTop (𝓝 b)) :
    Tendsto (fun N => relax (z N)^(L N)) atTop (𝓝 (Real.exp (-(b*‖ξ‖^2)) : ℂ)) := by
  have hpos : ∀ᶠ N in atTop, ‖z N‖^2 ≠ 0 := by
    filter_upwards [h.limit.eventually_ne h.nonzero] with N hN
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (right_ne_zero_of_mul hN))
  have h₁ : Tendsto (fun N => -(‖z N‖^2)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using h.delta.neg,
      (hpos.mono fun N hN => neg_ne_zero.mpr hN)⟩
  have h₂ := (hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_log one_ne_zero)).comp h₁
  simp only [Function.comp_def,smul_eq_mul,inv_one,Real.log_one,sub_zero,← sub_eq_add_neg] at h₂
  have h₃ := (h.length hb).neg.mul h₂
  rw [mul_one] at h₃
  apply h₃.rexp.ofReal.congr'
  filter_upwards [hpos,h.small] with N hN hN'
  have hx : 0 < 1-‖z N‖^2 := sub_pos.mpr hN'
  rw [← mul_neg,mul_assoc,← mul_assoc (-(‖z N‖^2)),
    mul_inv_cancel₀ (neg_ne_zero.mpr hN),one_mul,Real.exp_nat_mul,Real.exp_log hx,
    Complex.ofReal_pow]
  rfl

lemma Sized.add (h : Sized L) (g : Sized R) : Sized (fun N => L N + R N) := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨r,hr⟩ := g
  exact ⟨l+r,(hl.add hr).congr (fun N => by rw [scale,scale,scale,Nat.cast_add,add_div])⟩

lemma half_scale {b : ℝ} (hb : Tendsto (scale L) atTop (𝓝 b)) :
    Tendsto (scale (fun N => L N/2)) atTop (𝓝 (b/2)) ∧
    Tendsto (scale (fun N => L N-L N/2)) atTop (𝓝 (b/2)) := by
  have h₁ := hb.div_const 2
  have h₂ := (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.pow 2
  have h₃ := h₁.sub h₂
  rw [zero_pow (by decide : 2 ≠ 0),sub_zero] at h₃
  have hm : Tendsto (scale (fun N => L N/2)) atTop (𝓝 (b/2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h₃ h₁ (fun N => ?_) (fun N => ?_)
    · rw [scale,scale,div_right_comm,Pi.inv_apply,inv_pow,← one_div,← sub_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      have : (L N : ℝ) ≤ 2 * ((L N/2 : ℕ):ℝ) + 2 := by exact_mod_cast (by omega : L N ≤ 2*(L N/2)+2)
      linarith
    rw [scale,scale,div_right_comm (L N:ℝ)]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ (by norm_num)).mpr (by
      exact_mod_cast (by omega : (L N/2)*2 ≤ L N))) (sq_nonneg _)
  refine ⟨hm,?_⟩
  have hs := hb.sub hm
  rw [show b-b/2=b/2 by ring] at hs
  exact hs.congr fun N => by rw [scale,scale,scale,Nat.cast_sub (by omega),sub_div]

end Kpz.Fluctuation
