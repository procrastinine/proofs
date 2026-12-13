module

public import Squeezing.VelocityCorrection

@[expose] public section

/-!
# The adjoint corrected spin acts as the identity on its increment

The proof separates a charge-zero error, a charge-one radial error and
a small initial misalignment. The first two have the same norm as in
the Gibbs state. The last is controlled by the operator norm of the
increment, leaving a term of order one over the waiting time.
-/

noncomputable section
namespace Squeezing.Velocity
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum RotationSpectrum.Radius RotationSpectrum.Spin Filter
open scoped Topology

section Finite

variable {N k : ℕ} {σ H Q A S F : Op N} {β K C D L R t : ℝ}

theorem replace_bound (h : H.toLinearMap.IsSymmetric) (hq : Q.toLinearMap.IsSymmetric)
    (ha : Charged Q A 1) (hz : Charged Q F 1)
    (hσ : 0 ≤ σ) (hf : ∀ T, Commute Q T → mean σ T = gibbs H T β)
    (w : Absolute A S) (hal : Ward.prepared σ (star A - S) ≤ D/R)
    (e : Expansion H k K (K*N))
    (a : Average A k C (R^2)) (b : Average (star A) k C (R^2))
    (hβ : 0 < β) (hr : 0 < R) (ht : 0 < t)
    (hL : 0 ≤ L) (hn : ‖F‖ ≤ R/t * L) :
    Ward.prepared σ (star (correct A)*F-F) ≤
      thermal H ((star (correct A)-star A)*F) β + thermal H (star A*F-F*star A) β +
      thermal H (F*(1-star A*A)) β + L*((C+1)*(2*rootCost k K C β)+D)/t := by
  have hm : Ward.prepared σ (F*(star A-S)) ≤ L*D/t := by
    refine (prepared_mul hσ).trans ((mul_le_mul hn hal Ward.prepared_nonneg
      (by positivity)).trans_eq ?_)
    field_simp
  have hs : ‖S-1‖ ≤ C+1 :=
    (norm_sub_le _ _).trans (add_le_add (w.norm_le.trans (Expansion.norm a)) norm_one.le)
  have hw : Ward.prepared σ (F*(S-1)) ≤ thermal H (F*(1-star A*A)) β +
      L*((C+1)*(2*rootCost k K C β))/t := by
    have hq' := Charged.zero.mpr (w.commute (ha.invariant hq))
    rw [(hz.mul (hq'.sub (Charged.identity Q))).fixed hq hf]
    refine (w.product_distance h).trans (add_le_add_right ?_ _)
    have hc := a.positive
    refine (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hn hs (norm_nonneg _)
        (by positivity))) (w.root_rate a b h e hβ.le hr) hs_nonneg (by positivity)).trans_eq ?_
    field_simp
  have he : star (correct A)*F-F =
      (star (correct A)*F-F*star A)+F*(S-1)+F*(star A-S) := by
    rw [mul_sub,mul_sub,mul_one]
    abel
  have hp : Ward.prepared σ (star (correct A)*F-F*star A) ≤
      thermal H ((star (correct A)-star A)*F) β + thermal H (star A*F-F*star A) β := by
    have h₁ := ((charged_correct hq ha).adjoint hq).mul hz
    have h₂ := hz.mul (ha.adjoint hq)
    rw [neg_add_cancel] at h₁
    rw [add_neg_cancel] at h₂
    rw [(h₁.sub h₂).fixed hq hf,
      show star (correct A)*F-F*star A = (star (correct A)-star A)*F +
        (star A*F-F*star A) by rw [sub_mul]; abel]
    exact thermal_add h
  rw [he]
  exact (prepared_add hσ).trans ((add_le_add
    ((prepared_add hσ).trans (add_le_add hp hw)) hm).trans_eq (by ring))

end Finite

variable {α : Type*} {l : Filter α} {N : α → ℕ}
  {H A S Q σ : ∀ i, Op (N i)} {R t : α → ℝ} {k : ℕ} {β K C D : ℝ}

theorem OrderedPath.replace (p : OrderedPath l H A R t k K C β)
    (hq : ∀ i, (Q i).toLinearMap.IsSymmetric) (hc : ∀ i, Commute (H i) (Q i))
    (ha : ∀ i, Charged (Q i) (A i) 1) (hσ : ∀ i, 0 ≤ σ i)
    (hf : ∀ i T, Commute (Q i) T → mean (σ i) T = gibbs (H i) T β)
    (w : ∀ i, Absolute (A i) (S i))
    (hal : ∀ᶠ i in l, Ward.prepared (σ i) (star (A i)-S i) ≤ D/R i) :
    Tendsto (fun i => Ward.prepared (σ i)
      (star (correct (A i))*jump (H i) (correct (A i)) (R i) (t i)-
        jump (H i) (correct (A i)) (R i) (t i))) l (𝓝 0) := by
  have ht := (tendsto_inv_atTop_zero.comp p.waiting).const_mul
    ((2*correctedBudget C)*((C+1)*(2*rootCost k K C β)+D))
  have hh := ((p.corrected_left.add p.corrected_cross).add p.corrected_radial).add ht
  rw [mul_zero,add_zero,add_zero,add_zero] at hh
  refine squeeze_zero' (Eventually.of_forall fun _ => Ward.prepared_nonneg) ?_ hh
  filter_upwards [p.energy,p.average,p.adjoint,p.corrected_local,p.time,p.corrected_cap,hal]
    with i ei ai bi ci ti ni hi
  simpa only [Function.comp_apply,div_eq_mul_inv] using!
    replace_bound (p.hermitian i) (hq i) (ha i)
      (jump_charge (p.hermitian i) (hc i) (charged_correct (hq i) (ha i)))
      (hσ i) (hf i) (w i) hi ei ai bi p.temp (p.scale i) ti
      (mul_nonneg (by norm_num) ci.positive) ni

end Squeezing.Velocity
