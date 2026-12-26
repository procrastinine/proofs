import Kpz.ThermalState.Kubo
import Kpz.Experiment.TwistBound

/-!
# Comparing imaginary-time evolutions

Duhamel's formula lets us add one layer of interactions around a spin.
If the new interaction commutes with a smaller evolution, the source
at this step is the error from the preceding step. The resulting
nested integrals give a factorial in the spatial distance.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Interval
namespace Kpz.ThermalState
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (H G A : Matrix ι ι ℂ) (s t : ℝ)

omit H in
/-- A homomorphism of matrix algebras maps the weight of an energy to the weight of its image. -/
theorem weight_hom {κ : Type*} [Fintype κ] [DecidableEq κ] (φ : Matrix ι ι ℂ →ₐ[ℂ] Matrix κ κ ℂ) (H : Matrix ι ι ℂ) (β : ℝ) :
    weight (φ H) β = φ (weight H β) := by
  have h := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) φ φ.toLinearMap.continuous_of_finiteDimensional
    (β • (-H)) ((NormedSpace.expSeries_radius_eq_top ℂ (Matrix ι ι ℂ)).symm ▸ edist_lt_top _ _)
  rw [← Complex.coe_smul, map_smul, map_neg, Complex.coe_smul, Complex.coe_smul] at h
  exact h.symm

theorem norm_weight [Nonempty ι] : ‖weight H t‖ ≤ Real.exp (|t| * ‖H‖) := by
  unfold weight
  refine (Kpz.Experiment.norm_exp_le _).trans ?_
  rw [norm_smul, norm_neg, Real.norm_eq_abs]

theorem norm_imaginary [Nonempty ι] :
    ‖imaginary H t A‖ ≤ Real.exp (2 * |t| * ‖H‖) * ‖A‖ := by
  rw [imaginary]
  calc
    _ ≤ ‖weight H (-t)‖ * ‖A‖ * ‖weight H t‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ Real.exp (|-t| * ‖H‖) * ‖A‖ * Real.exp (|t| * ‖H‖) := by
      gcongr <;> exact norm_weight _ _
    _ = _ := by
      rw [mul_right_comm, ← Real.exp_add, abs_neg]
      congr 2
      ring

theorem continuous_weight : Continuous (weight H) :=
  continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_weight H t).continuousAt)

theorem continuous_imaginary : Continuous (fun t => imaginary H t A) :=
  continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_imaginary H A t).continuousAt)

theorem hasDerivAt_imaginary_comm :
    HasDerivAt (fun u => imaginary H u A) (H * imaginary H t A - imaginary H t A * H) t := by
  refine (hasDerivAt_imaginary H A t).congr_deriv ?_
  have h₁ := (commute_weight H (-t) (Commute.refl _)).eq
  have h₂ := (commute_weight H t (Commute.refl _)).eq
  simp only [imaginary, Matrix.mul_sub, Matrix.sub_mul]
  rw [← Matrix.mul_assoc _ H A, h₁]
  simp only [Matrix.mul_assoc, h₂]

/-- The commutator that drives the change from Hamiltonian `G` to `H`. -/
def changeSource (t : ℝ) :=
  (G-H) * imaginary G t A - imaginary G t A * (G-H)

private theorem interpolation_rule {R : Type*} [Ring R] (P X M H G : R) :
    (-(P*H) * X + P * (G * X - X * G)) * M + P * X * (H * M) =
      P * ((G-H) * X - X * (G-H)) * M := by
  noncomm_ring

private theorem hasDerivAt_left_weight :
    HasDerivAt (fun u => weight H (-(s-u))) (-(weight H (-(s-t)) * H)) t := by
  have hd : HasDerivAt (fun u : ℝ => s-u) (-1) t := (hasDerivAt_id' t).const_sub s
  refine ((hasDerivAt_weight_neg H (s-t)).scomp t hd).congr_deriv ?_
  exact neg_one_smul ℝ _

private theorem hasDerivAt_right_weight :
    HasDerivAt (fun u => weight H (s-u)) (H * weight H (s-t)) t := by
  have hd : HasDerivAt (fun u : ℝ => s-u) (-1) t := (hasDerivAt_id' t).const_sub s
  have hd' : HasDerivAt (weight H) ((-H) * weight H (s-t)) (s-t) :=
    hasDerivAt_exp_smul_const' (-H) (s-t)
  refine (hd'.scomp t hd).congr_deriv ?_
  rw [neg_one_smul, Matrix.neg_mul, neg_neg]

theorem hasDerivAt_interpolation :
    HasDerivAt (fun u => imaginary H (s-u) (imaginary G u A))
      (imaginary H (s-t) (changeSource H G A t)) t := by
  have h₁ := hasDerivAt_left_weight H s t
  have h₂ := hasDerivAt_right_weight H s t
  refine ((h₁.mul (hasDerivAt_imaginary_comm G A t)).mul h₂).congr_deriv ?_
  exact interpolation_rule (weight H (-(s-t))) (imaginary G t A) (weight H (s-t)) H G

theorem imaginary_difference :
    imaginary G s A - imaginary H s A =
      ∫ t in (0:ℝ)..s, imaginary H (s-t) (changeSource H G A t) := by
  have hc : Continuous (fun t => imaginary H (s-t) (changeSource H G A t)) := by
    have hw := continuous_weight H
    have hv := continuous_imaginary G A
    exact ((hw.comp (continuous_const.sub continuous_id).neg).mul
      ((continuous_const.mul hv).sub (hv.mul continuous_const))).mul
      (hw.comp (continuous_const.sub continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_interpolation H G A s t) (hc.intervalIntegrable _ _)]
  simp

theorem norm_comm_le (K B : Matrix ι ι ℂ) :
    ‖K*B-B*K‖ ≤ 2 * ‖K‖ * ‖B‖ := by
  calc
    _ ≤ ‖K‖ * ‖B‖ + ‖B‖ * ‖K‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ = _ := by ring

theorem norm_changeSource_le (B : Matrix ι ι ℂ) (hB : Commute (G-H) B) :
    ‖changeSource H G A t‖ ≤ 2 * ‖G-H‖ * ‖imaginary G t A - B‖ := by
  refine le_trans ?_ (norm_comm_le _ _)
  rw [Matrix.mul_sub, Matrix.sub_mul _ B, hB.eq, sub_sub_sub_cancel_right]
  exact le_rfl

/-- The norm of the difference is controlled by a scalar integral.
The reference `B` can depend on time, and need only commute with
the newly added interaction. -/
theorem norm_imaginary_difference [Nonempty ι] (hs : 0 ≤ s)
    (B : ℝ → Matrix ι ι ℂ) (hB : ∀ t, Commute (G-H) (B t))
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 s)
    (hmajor : ∀ t ∈ Set.Icc 0 s,
      Real.exp (2 * (s-t) * ‖H‖) * (2 * ‖G-H‖ * ‖imaginary G t A - B t‖) ≤ g t) :
    ‖imaginary G s A - imaginary H s A‖ ≤ ∫ t in (0:ℝ)..s, g t := by
  rw [imaginary_difference]
  apply intervalIntegral.norm_integral_le_of_norm_le hs _ hg
  refine ae_of_all _ (fun t ht => ?_)
  refine (norm_imaginary _ _ _).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
  exact (mul_le_mul_of_nonneg_left (norm_changeSource_le H G A t _ (hB t))
    (Real.exp_pos _).le).trans (hmajor t ⟨ht.1.le, ht.2⟩)

end Kpz.ThermalState
