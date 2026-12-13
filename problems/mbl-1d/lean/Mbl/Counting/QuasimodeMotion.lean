module

public import Mbl.Counting.Eigenstate
public import Mbl.Memory.Sign

/-!
# A charge probability in an approximate energy eigenstate

A spectral residual controls the derivative of an expectation
through the commutator with the Hamiltonian. For a projection, subtracting half
the identity halves the operator norm in this estimate.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting

open Matrix Finset Mbl.TraceBasis Mbl.Memory Mbl.Probability Mbl.Probability.Packet
open Mbl.LateTime (mean mean_const mean_coords mean_elem mean_sub orbit_continuous)
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {K I : Type*} [Fintype K] [DecidableEq K]
    {P : I → Matrix K K ℂ} {H U : Matrix K K ℂ}
    {T : ℝ} {v : K → ℂ}

private lemma commutator_residual (hH : H.IsHermitian) (A : Matrix K K ℂ)
    (hv : size v = 1) (e : ℝ) :
    ‖elem v (H * A - A * H) v‖ ≤ 2 * ‖A‖ * size (H *ᵥ v - (e : ℂ) • v) := by
  let r := H *ᵥ v - (e : ℂ) • v
  have he : elem v (H * A - A * H) v = elem r A v - elem v A r := by
    simp only [elem, r, sub_mulVec, dotProduct_sub, star_sub, sub_dotProduct, star_mulVec,
      hH.eq, star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct,
      mulVec_sub, mulVec_smul, dotProduct_smul, ← dotProduct_mulVec, mulVec_mulVec]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add (elem_bound _ _ _) (elem_bound _ _ _)).trans_eq ?_)
  rw [hv]
  unfold r
  ring

private lemma reflection_norm [Nonempty K] (hp : Projective P) (i : I) :
    ‖P i + P i - 1‖ = 1 := by
  have hP := (hp.positive i).isHermitian
  refine CStarRing.norm_of_mem_unitary (unitary_of_sign
    ((hP.add hP).sub Matrix.isHermitian_one) ?_)
  simp only [sub_mul, mul_sub, add_mul, mul_add, hp.idempotent, one_mul, mul_one]
  abel

private lemma projection_residual [Nonempty K] (hH : H.IsHermitian)
    (hp : Projective P) (hv : size v = 1) (e : ℝ) (i : I) :
    ‖elem v (H * P i - P i * H) v‖ ≤ size (H *ᵥ v - (e : ℂ) • v) := by
  have hb := commutator_residual hH (P i + P i - 1) hv e
  have he : H * (P i + P i - 1) - (P i + P i - 1) * H =
      (2 : ℝ) • (H * P i - P i * H) := by
    simp only [mul_sub, sub_mul, mul_add, add_mul, one_mul, mul_one, two_smul]
    abel
  rw [he, reflection_norm hp] at hb
  simp only [elem, smul_mulVec, dotProduct_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 2)] at hb
  unfold elem
  linarith

private lemma orbit_projective (hH : H.IsHermitian) (hp : Projective P) (s : ℝ) :
    Projective (fun i => orbit H (P i) s) := by
  refine ⟨⟨fun i => (hp.positive i).mul_mul_conjTranspose_same (propagator H s), ?_⟩, ?_, ?_⟩
  · let V := propagator H s
    have hu : V ∈ unitary (Matrix K K ℂ) := propagator_unitary hH.isSelfAdjoint s
    have ht := (hp.total.mul_left V).mul_right (star V)
    rw [mul_one, (Unitary.mem_iff.mp hu).2] at ht
    exact ht
  · intro i
    rw [← orbit_mul hH.isSelfAdjoint, hp.idempotent]
  · intro i j h
    rw [← orbit_mul hH.isSelfAdjoint, hp.orthogonal i j h]
    simp [orbit, mixedOrbit]

private def elemMap (v : K → ℂ) : Matrix K K ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => elem v A v
    map_add' := fun A B => by rw [elem, add_mulVec, dotProduct_add]; rfl
    map_smul' := fun a A => by rw [elem, smul_mulVec, dotProduct_smul]; rfl }

/-- At time t the probability of any one sector has changed by at
most |t| times the residual. -/
theorem quasimode_motion [Nonempty K] (hH : H.IsHermitian)
    (hp : Projective P) (hv : size v = 1) (e : ℝ) (i : I) (t : ℝ) :
    ‖elem v (orbit H (P i) t) v - elem v (P i) v‖ ≤
      size (H *ᵥ v - (e : ℂ) • v) * |t| := by
  let G := Complex.I • (H * P i - P i * H)
  have he (s : ℝ) : orbit H G s =
      Complex.I • (H * orbit H (P i) s - orbit H (P i) s * H) := by
    have hs (X : Matrix K K ℂ) : orbit H (Complex.I • X) s = Complex.I • orbit H X s := by
      rw [orbit,mixedOrbit,mul_smul_comm,smul_mul_assoc]; rfl
    rw [show G = _ from rfl, hs, orbit_sub, orbit_mul hH.isSelfAdjoint,
      orbit_mul hH.isSelfAdjoint, orbit_eq_of_commute hH.isSelfAdjoint (Commute.refl _)]
  have hd (s : ℝ) : HasDerivAt (fun u => elem v (orbit H (P i) u) v)
      (elem v (orbit H G s) v) s :=
    (elemMap v).hasFDerivAt.comp_hasDerivAt s
      (mixedOrbit_hasDerivAt hH.isSelfAdjoint H (P i) s)
  have hb (s : ℝ) :
      ‖elem v (orbit H G s) v‖ ≤ size (H *ᵥ v - (e : ℂ) • v) := by
    rw [he, elem, smul_mulVec, dotProduct_smul, norm_smul, Complex.norm_I, one_mul]
    exact projection_residual hH (orbit_projective hH hp s) hv e i
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.univ) (f := fun u => elem v (orbit H (P i) u) v)
    (f' := fun u => elem v (orbit H G u) v)
    (fun u _ => (hd u).hasDerivWithinAt) (fun u _ => hb u) convex_univ
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
  simpa only [orbit_zero, sub_zero, Real.norm_eq_abs] using h

private lemma shift_orbit (hH : H.IsHermitian) (X : Matrix K K ℂ) (s t : ℝ) :
    coords (propagator H s) (orbit H X t) = orbit H X (t-s) := by
  have he : propagator H (t-s) = star (propagator H s) * propagator H t := by
    let : NormedAlgebra ℚ (Matrix K K ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
    rw [star_propagator hH.isSelfAdjoint, propagator, propagator, sub_eq_neg_add,
      add_smul, smul_neg, ← neg_smul]
    exact NormedSpace.exp_add_of_commute
      (((Commute.refl (Complex.I • H)).smul_left (-s)).smul_right t)
  simp only [coords, orbit, mixedOrbit, he, star_mul, star_star, mul_assoc]

private lemma centered_abs (hT : 0 < T) : (∫ t in (0:ℝ)..T, |t-T/2|) = T^2/4 := by
  have hc : Continuous (fun t : ℝ => |t-T/2|) := by fun_prop
  have hl : (∫ t in (0:ℝ)..T/2, |t-T/2|) = (∫ t in (0:ℝ)..T/2, (T/2 - t)) := by
    refine intervalIntegral.integral_congr ?_
    rw [Set.uIcc_of_le (by positivity)]
    exact fun t ht => (abs_of_nonpos (sub_nonpos.mpr ht.2)).trans (neg_sub _ _)
  have hr : (∫ t in T/2..T, |t-T/2|) = (∫ t in T/2..T, (t - T/2)) := by
    refine intervalIntegral.integral_congr ?_
    rw [Set.uIcc_of_le (by linarith)]
    exact fun t ht => abs_of_nonneg (sub_nonneg.mpr ht.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (T/2))
    (hc.intervalIntegrable (T/2) T), hl, hr,
    intervalIntegral.integral_sub intervalIntegrable_const (continuous_id'.intervalIntegrable _ _),
    intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const, integral_id, integral_id,
    smul_eq_mul, smul_eq_mul]
  ring

/-- Conjugating the time average by the propagator at the midpoint
centers the observation window, so the mean time displacement is T/4. -/
theorem quasimode_average [Nonempty K] (hH : H.IsHermitian)
    (hp : Projective P) (hv : size v = 1) (e : ℝ) (i : I) (hT : 0 < T) :
    ‖elem v (coords (propagator H (T/2)) (mean (orbit H (P i)) T)) v - elem v (P i) v‖ ≤
      size (H *ᵥ v - (e : ℂ) • v) * T / 4 := by
  let r := size (H *ᵥ v - (e : ℂ) • v)
  let W := propagator H (T/2)
  let F (t : ℝ) := elem v (coords W (orbit H (P i) t)) v
  let G (t : ℝ) := F t - elem v (P i) v
  have ho := orbit_continuous hH (P i)
  have hco : Continuous (fun t => coords W (orbit H (P i) t)) :=
    (continuous_const.mul ho).mul continuous_const
  have hf : Continuous F := (elemMap v).continuous.comp hco
  have hg : Continuous G := hf.sub continuous_const
  have h0 : Continuous (fun t : ℝ => r*|t-T/2|) := by fun_prop
  have h1 : ‖∫ t in (0:ℝ)..T, G t‖ ≤ ∫ t in (0:ℝ)..T, r*|t-T/2| := by
    refine (intervalIntegral.norm_integral_le_integral_norm hT.le).trans
      (intervalIntegral.integral_mono_on hT.le (hg.norm.intervalIntegrable _ _)
        (h0.intervalIntegrable _ _) (fun t _ => ?_))
    unfold G F W
    rw [shift_orbit hH]
    exact quasimode_motion hH hp hv e i _
  rw [intervalIntegral.integral_const_mul, centered_abs hT] at h1
  have he : mean G T = elem v (coords W (mean (orbit H (P i)) T)) v - elem v (P i) v := by
    unfold G
    rw [mean_sub hf continuous_const, mean_const hT, ← mean_coords ho]
    exact congrArg (· - elem v (P i) v) (mean_elem hco v v T)
  rw [← he, mean, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < T⁻¹)]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ T⁻¹)).trans_eq ?_
  change T⁻¹ * (r * _) = r * T / 4
  field_simp

end Mbl.Counting
