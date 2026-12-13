module

public import Mbl.Counting.PowerFinite

/-!
# Current insertion after changing the angle

Multiplying the shifted average by the extra phase can be done on
either side of the extensive current. The price is governed by the
commutator with the generator, independent of its full norm. A change
of time costs only the second-moment correction.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.Power

open Matrix Finset MeasureTheory Mbl.Memory
open scoped Matrix.Norms.L2Operator

open ScaleDecay

variable {K : Type*} [Fintype K] [DecidableEq K]
    {H N M J U : Matrix K K ℂ} {u s h : ℝ}

/-- The mean-square current can change under time translation only
through the conjugated second moment. -/
theorem current_change (hu : U ∈ unitary (Matrix K K ℂ)) (hJ : J.IsHermitian)
    (G : Matrix K K ℂ) :
    hsSq (J*coords U G) ≤ hsSq (J*G) +
      ‖tau (G*star G*(coords (star U) (J^2)-J^2))‖ := by
  rw [← square_identity (Unitary.star_mem hu) hJ G,star_star,Complex.norm_real,Real.norm_eq_abs]
  linarith only [le_abs_self (hsSq (J*coords U G) - hsSq (J*G))]

theorem phase_current (hM : M.IsHermitian) (J G : Matrix K K ℂ) (h : ℝ) :
    hsSq (J*propagator M h*G) ≤ 2*hsSq (J*G) + 2*h^2*‖M*J-J*M‖^2*hsSq G := by
  let V := propagator M h
  have hc : ‖J*V-V*J‖ ≤ |h| * ‖M*J-J*M‖ := by
    rw [norm_sub_rev]
    exact phase_commutator hM.isSelfAdjoint J h
  have hh := (sqrt_hsSq_mul (J*V-V*J) G).trans
     (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))
  have h₁ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2
  rw [Real.sq_sqrt (hsSq_nonneg _),mul_pow,Real.sq_sqrt (hsSq_nonneg _),mul_pow,sq_abs] at h₁
  have he := hsSq_parallelogram (V*(J*G)) ((J*V-V*J)*G)
  rw [show V*(J*G)+(J*V-V*J)*G = J*V*G by noncomm_ring,
    hsSq_unitary_mul (propagator_unitary hM.isSelfAdjoint h)] at he
  change hsSq (J*V*G) ≤ _
  linarith only [h₁,he,hsSq_nonneg (V*(J*G)-(J*V-V*J)*G)]

variable [Nonempty K]

/-- The integrated current cost of the short average is one of the
two nonnegative contributions to the total cost. -/
theorem current_total (hH : H.IsHermitian) (hN : N.IsHermitian) (J : Matrix K K ℂ)
    (hu : 0 < u) :
    (∫ a, hsSq (J*short H N u a) ∂angle) ≤ total H N J u := by
  have hi : Integrable (fun a => hsSq (J*short H N u a)) angle := by
    have hm := (cost_integrable hH hN J hu).sub (slope_integrable hH hN hu)
    simpa only [cost,Pi.sub_def,add_sub_cancel_left] using hm
  exact integral_mono hi (cost_integrable hH hN J hu)
    fun a => le_add_of_nonneg_left (hsSq_nonneg _)

/-- The cost of the shifted and translated average is controlled by
the two old costs, the commutator at the remote phase, and the change
of the current square tested on the central density. -/
theorem inserted_current (hH : H.IsHermitian) (hN : N.IsHermitian)
    (hM : M.IsHermitian) (hJ : J.IsHermitian) (hu : 0 < u) (hh : |h| ≤ 1)
    (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsq : ∀ a : ℝ, |a| ≤ u → ‖tau (short H N u a * star (short H N u a) *
      (coords (star (propagator H s)) (J^2)-J^2))‖ ≤ δ) :
    (∫ a, hsSq (J*propagator M h*coords (propagator H s) (short H N u (a+h))) ∂angle) ≤
      6*total H N J u + 6*h^2*‖M*J-J*M‖^2 * shortWeight H N u +
        6*δ + 3*‖J‖^2*Real.exp (-u) := by
  let F := short H N u
  let V := propagator H s
  let A := 2*h^2*‖M*J-J*M‖^2
  let f := fun a => hsSq (J*propagator M h*coords V (F a))
  have hi : Integrable f angle := by
    have hf := short_finite hH hN hM hM hJ hu s h
    have hh' := integrable_shift hf.shifted (h := -h) (by rwa [abs_neg])
    simpa only [Test.shifted,shortTest,neg_add_cancel_right,add_neg_cancel_right,
      add_neg_cancel_left,neg_add_cancel_left] using hh'
  have hi₁ := (cost_integrable hH hN J hu).const_mul 2
  have hi₂ := (short_integrable hH hN hu).const_mul A
  have hb (a : ℝ) : f a ≤ ‖J‖^2 := by
    refine (hsSq_le_sq_opNorm _).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    refine (norm_mul_le _ _).trans ?_
    rw [CStarRing.norm_mul_mem_unitary _ (propagator_unitary hM.isSelfAdjoint _),
      coords_norm (propagator_unitary hH.isSelfAdjoint _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (short_bound hH hN hu a)
  have ht := angle_truncate (C := ‖J‖^2) (ε := 2*δ) hu.le
    ((hi.sub hi₁).sub hi₂) (by positivity) (fun a ha => by
      have h₁ := phase_current hM J (coords V (F a)) h
      rw [coords_hsSq (propagator_unitary hH.isSelfAdjoint s)] at h₁
      have h₂ := current_change (propagator_unitary hH.isSelfAdjoint s) hJ (F a)
      change f a - 2 * cost H N J u a - A * hsSq (F a) ≤ 2*δ
      unfold f A V F at *
      unfold cost
      linarith only [h₁,h₂,hsq a ha,hsSq_nonneg (slope H N u a)]) (fun a => by
        change f a - 2 * cost H N J u a - A * hsSq (F a) ≤ ‖J‖^2
        have hn : 0 ≤ A := by unfold A; positivity
        exact (sub_le_self _ (mul_nonneg hn (hsSq_nonneg _))).trans
          ((sub_le_self _ (mul_nonneg (by norm_num) (cost_nonneg _ _ _ _ _))).trans (hb a)))
  rw [integral_sub' (hi.sub hi₁) hi₂,integral_sub' hi hi₁,integral_const_mul,
    integral_const_mul] at ht
  refine (angle_shift_le hi (fun _ => hsSq_nonneg _) hh).trans ?_
  unfold total shortWeight
  unfold A at ht
  linarith only [ht]

end Mbl.Counting.Power
