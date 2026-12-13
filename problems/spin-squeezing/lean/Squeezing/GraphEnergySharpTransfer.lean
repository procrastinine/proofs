module

public import Squeezing.GraphEnergySharpBessel

@[expose] public section

/-!
# Passing an earlier record through a later measurement

The centers are held fixed during this comparison. Summing the squared
triangle inequality over the earlier modes and using the Bessel estimate
costs twice their old quadratic loss plus a term linear in the record size.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {A : Single}
  {v : ι → Fin N → ℝ} {L : ℝ} {u : Fin N → ℝ} {P : κ → Op N}
  {U σ : Op N}

theorem deviation_form (h : U.toLinearMap.IsSymmetric) (t : ℝ) (w : Space N) :
    expval (deviation U t) w = ‖U w - (t:ℂ) • w‖^2 := by
  have hs : inner ℂ (U w) w = inner ℂ w (U w) := h _ _
  rw [deviation,line,eval_sub,eval_sub,show expval (U*U) w = ‖U w‖^2 from Ward.expval_square h w,
    norm_sub_sq (𝕜:=ℂ),inner_smul_right,hs,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs]
  simp only [expval,smul_apply,inner_smul_right,one_apply_eq_self,Complex.re_ofReal_mul,
    RCLike.re_to_complex,Ward.norm_square]
  ring

theorem triangle_sq (x y : Space N) : ‖x+y‖^2 ≤ 2*‖x‖^2 + 2*‖y‖^2 := by
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2,
    sq_nonneg (‖x‖-‖y‖)]

theorem Measurement.loss (hp : Measurement P) (h : U.toLinearMap.IsSymmetric)
    (t : ℝ) (w : Space N) :
    expval (channel P (deviation U t)) w ≤
      2*expval (deviation U t) w + 2*∑ n, ‖U (P n w)-P n (U w)‖^2 := by
  have hh (n) : expval (deviation U t) (P n w) ≤
      2*‖P n (U w - (t:ℂ) • w)‖^2 + 2*‖U (P n w)-P n (U w)‖^2 := by
    rw [deviation_form h,show U (P n w) - (t:ℂ) • P n w =
      P n (U w - (t:ℂ) • w) + (U (P n w)-P n (U w)) by rw [map_sub,map_smul]; abel]
    exact triangle_sq _ _
  rw [channel,compress,eval_sum]
  simp_rw [sandwich_form (hp.symmetric _)]
  refine (Finset.sum_le_sum fun n _ => hh n).trans ?_
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hp.parseval,deviation_form h]

theorem Frame.loss_form (hv : Frame v L) (hl : 0 ≤ L) (hp : Localized P u) (ha : Axis A)
    (t : ι → ℝ) (w : Space N) :
    expval (channel P (losses A v t)) w ≤
      2*expval (losses A v t) w + 8*L*(∑ j, u j^2)*‖w‖^2 := by
  rw [losses,channel_sum,eval_sum,eval_sum]
  refine (Finset.sum_le_sum fun i _ =>
    hp.loss (row_symmetric ha (v i)) (t i) w).trans ?_
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  linarith only [hv.commutator hl hp ha w]

theorem Frame.loss (hv : Frame v L) (hl : 0 ≤ L) (hp : Localized P u) (ha : Axis A)
    (d : Density σ) (t : ι → ℝ) :
    mean σ (channel P (losses A v t)) ≤
      2*mean σ (losses A v t) + 8*L*(∑ j, u j^2) := by
  rw [d.diagonal,d.diagonal (losses _ _ _)]
  refine (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hv.loss_form hl hp ha t (d.basis i)) (d.p_nonneg _)).trans ?_
  simp only [d.basis.norm_eq_one,one_pow,mul_one,mul_add,Finset.sum_add_distrib,
    mul_left_comm (d.p _) 2,←Finset.mul_sum,←Finset.sum_mul,d.sum_p,one_mul,le_refl]

theorem Panel.transfer [DecidableEq ι] {B : Single} (p : Panel N B) (hv : Frame v L)
    (hl : 0 ≤ L) (ha : Axis A) (d : Density σ) (t : ι → ℝ) :
    mean σ (channel (p.P v) (losses A v t)) ≤
      2*mean σ (losses A v t) + 8*L*Fintype.card ι := by
  simpa only [hv.trace] using hv.loss hl (p.localized v) ha d t

end Squeezing.GraphEnergy.Sharp
