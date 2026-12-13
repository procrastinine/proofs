module

public import Squeezing.VelocityPointerFeedback
public import Squeezing.WardAbsolute

@[expose] public section

/-!
# Alignment to the positive radius, including vanishing radius

An approximate common eigenvector of an operator and its adjoint at
a nonnegative value is also an approximate eigenvector of its absolute
value. A convex combination in each spectral subspace gives a uniform
estimate even near zero.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

variable {N : ℕ} {A S : Op N}

theorem barycenter_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) {z x y : ℂ}
    (he : (a:ℂ)*z + (b:ℂ)*z = (a:ℂ)*x + (b:ℂ)*y) : ‖z‖^2 ≤ ‖x‖^2 + ‖y‖^2 := by
  rw [←add_mul,←Complex.ofReal_add] at he
  have h := (congrArg norm he).trans_le (norm_add_le _ _)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_pos hb,
    abs_of_pos (add_pos_of_nonneg_of_pos ha hb)] at h
  rcases le_total ‖x‖ ‖y‖ with hx|hy
  · have hu : ‖z‖ ≤ ‖y‖ := by
      apply le_of_mul_le_mul_left _ (add_pos_of_nonneg_of_pos ha hb)
      conv_rhs => rw [add_mul]
      exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left hx ha) _)
    exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans (le_add_of_nonneg_left (sq_nonneg _))
  have hu : ‖z‖ ≤ ‖x‖ := by
    apply le_of_mul_le_mul_left _ (add_pos_of_nonneg_of_pos ha hb)
    conv_rhs => rw [add_mul]
    exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hy hb.le) _)
  exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem radial_mix (hs : 0 ≤ S) {a : ℝ} (ha : 0 < a) {z x y : Space N}
    (he : S z + (a:ℂ) • z = S x + (a:ℂ) • y) : ‖z‖^2 ≤ ‖x‖^2 + ‖y‖^2 := by
  obtain ⟨b,d,hb,hd⟩ := positive_basis hs
  rw [←b.sum_sq_norm_inner_right,←b.sum_sq_norm_inner_right y,←b.sum_sq_norm_inner_right x,
    ←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => barycenter_sq (hd i) ha ?_
  have ht := congrArg (inner ℂ (b i)) he
  simp only [inner_add_right,inner_smul_right,entry_eval hb] at ht
  exact ht

theorem radial_error (hs : Absolute A S) {a : ℝ} (ha : 0 ≤ a) (v : Space N) :
    ‖S v - (a:ℂ) • v‖^2 ≤ ‖A v - (a:ℂ) • v‖^2 + ‖star A v - (a:ℂ) • v‖^2 := by
  rcases ha.eq_or_lt with h|h
  · subst a
    simp only [Complex.ofReal_zero,zero_smul,sub_zero,hs.action]
    exact le_add_of_nonneg_right (sq_nonneg _)
  obtain ⟨V,hv,he⟩ := hs.polar
  have he' : S*star V = star A := by rw [←he,star_mul,hs.star_eq]
  have hc (u : Space N) : ‖star V u‖ ≤ ‖u‖ := by
    refine ((star V).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rw [ContinuousLinearMap.star_eq_adjoint,LinearIsometryEquiv.norm_map]
    exact hv
  refine le_trans (radial_mix hs.positive h (x:=star V (A v - (a:ℂ) • v))
    (y:=star A v - (a:ℂ) • v) ?_) (add_le_add_left
      (pow_le_pow_left₀ (norm_nonneg _) (hc _) 2) _)
  rw [←mul_apply_eq_comp S (star V),he',map_sub,map_smul,map_sub,map_smul,
    ←mul_apply_eq_comp S S,hs.square,mul_apply_eq_comp,smul_sub,smul_sub]
  abel

theorem absolute_error (hs : Absolute A S) {a : ℝ} (ha : 0 ≤ a) (v : Space N) :
    ‖(A-S) v‖^2 ≤
      4 * ‖A v - (a:ℂ) • v‖^2 + 2 * ‖star A v - (a:ℂ) • v‖^2 := by
  rw [sub_apply,←sub_sub_sub_cancel_right _ _ ((a:ℂ) • v)]
  exact (norm_diff _ _).trans (by linarith only [radial_error hs ha v])

theorem aligned_absolute {X Y Q : Op N} (p : Meter X) (s : Meter Y)
    (hq : Q.toLinearMap.IsSymmetric) (ha : Charged Q (X+Complex.I • Y) 1)
    (hx : star X = X) (hy : star Y = Y) (hs : Absolute (X+Complex.I • Y) S)
    (w : ℕ) [NeZero w] (v : Space N) :
    ∑ j : Outcome w, ‖((X+Complex.I • Y)-S) (aligned Q p s j v)‖^2 ≤
      6 * loss X Y w * ‖v‖^2 := by
  obtain ⟨h₁,h₂⟩ := aligned_errors p s hq ha hx hy w v
  have h := add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 4))
    (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib] at h
  exact (Finset.sum_le_sum (fun j _ => absolute_error hs (norm_nonneg (mark p s j))
    (aligned Q p s j v))).trans (h.trans_eq (by ring))

end Squeezing.Velocity.Pointer
