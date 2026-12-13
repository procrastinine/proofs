module

public import Mbl.Counting.PowerGrowth
public import Mbl.Counting.PowerScale

/-!
# The comparison test for actual finite-time averages

The families used at the two angles are contractions, so all six
weighted square costs exist. We bound the spatial tail explicitly
in the same normalized trace used by the finite comparison.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.Power

open Matrix Finset MeasureTheory Mbl.Memory
open scoped Matrix.Norms.L2Operator

open ScaleDecay

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    {H M N L J E U Y F G : Matrix K K ℂ} {u s h : ℝ}

omit [Nonempty K] in
lemma norm_coords (hu : U ∈ unitary (Matrix K K ℂ)) (J : Matrix K K ℂ) :
    ‖coords U J-J‖ ≤ 2*‖J‖ :=
  (norm_sub_le _ _).trans_eq (by rw [coords_norm hu,two_mul])

/-- The spatial error admits a crude all-angle bound linear in the
operator norm of J. Only the central angle range needs localization. -/
theorem spatial_bound (hu : U ∈ unitary (Matrix K K ℂ))
    (he : E ∈ unitary (Matrix K K ℂ)) (hy : Y ∈ unitary (Matrix K K ℂ))
    (hf : ‖F‖ ≤ 1) (hg : ‖G‖ ≤ 1) (J : Matrix K K ℂ) :
    spatialCost U E Y F G J ≤ 8*‖J‖ := by
  have hb : ‖E*coords U G*star (coords U F)‖ ≤ 1 := by
    refine (norm_mul_le _ _).trans ?_
    rw [CStarRing.norm_mem_unitary_mul _ he,coords_norm hu,norm_star,coords_norm hu]
    exact (mul_le_of_le_one_left (norm_nonneg _) hg).trans hf
  have hd : ‖F*star F‖ ≤ 1 := by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) hf).trans hf
  have hz : ‖remote U E Y‖ ≤ 2 := by
    rw [remote,CStarRing.norm_mul_mem_unitary _ hy]
    exact (norm_coords (Unitary.star_mem hu) _).trans_eq
      (by rw [CStarRing.norm_of_mem_unitary he,mul_one])
  have h₁ := (norm_pair (E*coords U G*star (coords U F)) (coords U J-J)).trans
    (mul_le_mul hb (norm_coords hu J) (norm_nonneg _) zero_le_one)
  have h₂ := (split_norm (F*star F) J (remote U E Y)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul hd hz (norm_nonneg _) zero_le_one)
      (by positivity))
  unfold spatialCost boundary
  linarith only [h₁,h₂]

/-- U evolves for time s. N generates the twist at the original cut,
M the remote phase, and L compensates the angle difference. -/
def shortTest (hH : H.IsHermitian) (N : Matrix K K ℂ)
    (hM : M.IsHermitian) (hL : L.IsHermitian) (hJ : J.IsHermitian) (u s h : ℝ) :
    Test K ℝ where
  U := propagator H s
  M := M
  L := L
  J := J
  F := short H N u
  G a := short H N u (a+h)
  h := h
  unitary_U := propagator_unitary hH.isSelfAdjoint _
  hermitian_M := hM
  hermitian_L := hL
  hermitian_J := hJ

private lemma integrable_family {f : ℝ → Matrix K K ℂ} {C : ℝ} (hf : Continuous f)
    (hb : ∀ a, ‖f a‖ ≤ C) : Integrable (fun a => hsSq (f a)) angle := by
  refine Integrable.of_bound (hs_continuous.comp hf).aestronglyMeasurable (C^2)
    (Filter.Eventually.of_forall fun a => ?_)
  rw [Real.norm_of_nonneg (hsSq_nonneg _)]
  exact (hsSq_le_sq_opNorm _).trans (pow_le_pow_left₀ (norm_nonneg _) (hb a) 2)

/-- Finiteness for any pair of continuous contractions. -/
theorem Test.finite {T : Test K ℝ} (hf : Continuous T.F) (hg : Continuous T.G)
    (hf' : ∀ a, ‖T.F a‖ ≤ 1) (hg' : ∀ a, ‖T.G a‖ ≤ 1) : T.Finite ScaleDecay.angle := by
  have hu := T.unitary_U
  have he := propagator_unitary T.hermitian_M.isSelfAdjoint T.h
  have hy := propagator_unitary T.hermitian_L.isSelfAdjoint (-T.h)
  have hc {F : ℝ → Matrix K K ℂ} (h : Continuous F) (h' : ∀ a, ‖F a‖ ≤ 1) :
      Integrable (fun a => hsSq (coords T.U (F a)-F a)) ScaleDecay.angle := by
    refine integrable_family (C := 2) ?_ fun a => ?_
    · unfold coords
      fun_prop
    · exact (norm_coords hu _).trans (mul_le_of_le_one_right (by norm_num) (h' a))
  refine ⟨integrable_family hf hf',hc hf hf',hc hg hg',?_,?_,?_,?_⟩
  · refine integrable_family (C := 2) ?_ fun a => ?_
    · unfold Test.angle
      fun_prop
    · unfold Test.angle
      refine (norm_sub_le _ _).trans ?_
      rw [CStarRing.norm_mem_unitary_mul _ hy]
      linarith only [hf' a,hg' a]
  · refine integrable_family (C := ‖T.J‖) ?_ fun a => ?_
    · unfold current
      fun_prop
    · exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hf' a))
  · refine integrable_family (C := ‖T.J‖) ?_ fun a => ?_
    · unfold shifted coords
      fun_prop
    · unfold shifted
      refine (norm_mul_le _ _).trans ?_
      rw [CStarRing.norm_mul_mem_unitary _ he,coords_norm hu]
      exact mul_le_of_le_one_right (norm_nonneg _) (hg' a)
  · have hp : Continuous T.spatial := by
      unfold spatial spatialCost boundary splitError tau coords
      fun_prop
    refine Integrable.of_bound hp.aestronglyMeasurable (8*‖T.J‖)
      (Filter.Eventually.of_forall fun a => ?_)
    have hh : 0 ≤ T.spatial a := by unfold spatial spatialCost splitError; positivity
    rw [Real.norm_of_nonneg hh]
    exact spatial_bound hu he hy (hf' a) (hg' a) _

theorem short_finite (hH : H.IsHermitian) (hN : N.IsHermitian)
    (hM : M.IsHermitian) (hL : L.IsHermitian) (hJ : J.IsHermitian)
    (hu : 0 < u) (s h : ℝ) :
    (shortTest hH N hM hL hJ u s h).Finite angle := by
  have hc := short_continuous hH N u
  exact Test.finite (T := shortTest hH N hM hL hJ u s h) hc
    (hc.comp (continuous_id'.add (continuous_const (y := h))))
    (short_bound hH hN hu) (fun a => short_bound hH hN hu (a+h))

theorem short_spatial (hH : H.IsHermitian) (hN : N.IsHermitian)
    (hM : M.IsHermitian) (hL : L.IsHermitian) (hJ : J.IsHermitian)
    (hu : 0 < u) {ε : ℝ} (he : 0 ≤ ε)
    (hc : ∀ a : ℝ, |a| ≤ u → (shortTest hH N hM hL hJ u s h).spatial a ≤ ε) :
    (∫ a, (shortTest hH N hM hL hJ u s h).spatial a ∂angle) ≤
      ε + 8*‖J‖ * Real.exp (-u) :=
  angle_truncate hu.le (short_finite hH hN hM hL hJ hu s h).spatial he hc
    fun a => spatial_bound (propagator_unitary hH.isSelfAdjoint s)
      (propagator_unitary hM.isSelfAdjoint h) (propagator_unitary hL.isSelfAdjoint (-h))
      (short_bound hH hN hu a) (short_bound hH hN hu (a+h)) J

end Mbl.Counting.Power
