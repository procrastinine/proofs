module

public import Mbl.Counting.PowerGrowth

/-!
# Time changes of the actual finite matrix tests

The defect on translating an average by its own duration is exactly
four times the dyadic drop. Iterating and shifting the angle produces
both temporal terms of the remote comparison, with the same volume
on both sides.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.Power

open Matrix Finset MeasureTheory Mbl.Memory
open scoped Matrix.Norms.L2Operator

open ScaleDecay Real

variable {K : Type*} [Fintype K] [DecidableEq K]
    {H N : Matrix K K ℂ} {u h : ℝ}

theorem unit_defect {U : Matrix K K ℂ} (hu : U ∈ unitary (Matrix K K ℂ))
    (F : Matrix K K ℂ) :
    hsSq (coords U F-F) = 4 * (hsSq F - hsSq (doubled U F)) := by
  have hi : coords (star U) (coords U F-F) = F-coords (star U) F := by
    rw [coords_sub,coords_inv hu]
  have he := hsSq_parallelogram F (coords (star U) F)
  rw [coords_hsSq (Unitary.star_mem hu)] at he
  have hd := congrArg (fun x : ℝ => x^2) (smul_cost (1/2:ℂ) (F+coords (star U) F))
  rw [Real.sq_sqrt (hsSq_nonneg _),mul_pow,Real.sq_sqrt (hsSq_nonneg _),
    show ‖(1/2:ℂ)‖ = 1/2 by norm_num] at hd
  rw [← coords_hsSq (Unitary.star_mem hu) (coords U F-F),hi,doubled]
  linarith only [he,hd]

lemma temporal_iterate (hh : H.IsHermitian) (F : Matrix K K ℂ) (u : ℝ) (m : ℕ) :
    √(hsSq (coords (propagator H (m*u)) F-F)) ≤
      m * √(hsSq (coords (propagator H u) F-F)) := by
  induction m with
  | zero => simp [coords,hsSq]
  | succ m ih =>
    let V := propagator H (m*u)
    let U := propagator H u
    have he : coords (V*U) F-F =
        coords U (coords V F-F) + (coords U F-F) := by
      rw [coords_sub]
      simp only [coords,star_mul,mul_assoc]
      abel
    rw [Nat.cast_succ,add_mul,one_mul,propagator_times]
    change √(hsSq (coords (V*U) F-F)) ≤ _
    rw [he]
    refine (add_cost _ _).trans ?_
    rw [coords_hsSq (propagator_unitary hh.isSelfAdjoint _),add_mul,one_mul]
    exact add_le_add ih le_rfl

theorem temporal_pointwise (hh : H.IsHermitian) (N : Matrix K K ℂ)
    (u a : ℝ) (m : ℕ) :
    hsSq (coords (propagator H (m*u)) (short H N u a)-short H N u a) ≤
      4 * (m:ℝ)^2 * (hsSq (short H N u a) - hsSq (short H N (2*u) a)) := by
  have ht := pow_le_pow_left₀ (sqrt_nonneg _) (temporal_iterate hh (short H N u a) u m) 2
  rw [sq_sqrt (hsSq_nonneg _),mul_pow,sq_sqrt (hsSq_nonneg _),
    unit_defect (propagator_unitary hh.isSelfAdjoint u),← short_double hh] at ht
  exact ht.trans_eq (by ring)

variable [Nonempty K]

private lemma temporal_integrable (hh : H.IsHermitian) (hn : N.IsHermitian)
    (hu : 0 < u) (s : ℝ) :
    Integrable (fun a => hsSq (coords (propagator H s) (short H N u a)-short H N u a))
      angle := by
  have hc := short_continuous hh N u
  have hs : Continuous (fun a => coords (propagator H s) (short H N u a)-short H N u a) := by
    unfold coords
    fun_prop
  refine Integrable.of_bound (hs_continuous.comp hs).aestronglyMeasurable 4
    (Filter.Eventually.of_forall fun a => ?_)
  rw [norm_of_nonneg (hsSq_nonneg _)]
  refine (hsSq_sub_le _ _).trans ?_
  rw [coords_hsSq (propagator_unitary hh.isSelfAdjoint _)]
  linarith only [short_sq_le hh hn hu a]

/-- Both angles are estimated with the same dyadic loss. -/
theorem short_temporal (hh : H.IsHermitian) (hn : N.IsHermitian)
    (hu : 0 < u) (m : ℕ) (hs : |h| ≤ 1) :
    (∫ a, hsSq (coords (propagator H (m*u)) (short H N u (a+h))-short H N u (a+h))
      ∂angle) ≤ 12 * (m:ℝ)^2 * (shortWeight H N u - shortWeight H N (2*u)) := by
  have hi := temporal_integrable hh hn hu (m*u)
  have h₁ := short_integrable hh hn hu
  have h₂ := short_integrable hh hn (show 0 < 2*u by positivity)
  have hb := integral_mono hi ((h₁.sub h₂).const_mul (4*(m:ℝ)^2))
    (fun a => temporal_pointwise hh N u a m)
  rw [integral_const_mul,integral_sub' h₁ h₂] at hb
  refine (angle_shift_le hi (fun _ => hsSq_nonneg _) hs).trans ?_
  unfold shortWeight
  exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)

end Mbl.Counting.Power
