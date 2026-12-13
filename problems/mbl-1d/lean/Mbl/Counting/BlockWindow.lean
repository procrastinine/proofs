module

public import Mbl.Counting.BlockTrace
public import Mbl.Limits.LocalSpectrumTime
public import Mbl.LateTime.Window

/-!
# Two forms of a finite-time memory

A triangular sampling of the time difference reproduces the squared
norm of the time average. The scalar identity works both for a
strongly continuous unitary group on a Hilbert space and for the
normalized tracial inner product of a finite quantum system.
-/

@[expose] public section

noncomputable section

namespace Mbl.Counting

open Finset Matrix Mbl.TraceBasis Mbl.Memory MeasureTheory
open Mbl.LateTime (normalizedTrace)
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Block

open Mbl.LateTime (mean mean_map)

private theorem triangular_double {f : ℝ → ℝ} (hf : Continuous f)
    (he : ∀ t, f (-t) = f t) (T : ℝ) :
    triangular f T = T⁻¹ * ∫ s in (0:ℝ)..T, T⁻¹ * ∫ t in -s..T-s, f t := by
  let F (u : ℝ) := ∫ t in (0:ℝ)..u, f t
  have hF (u : ℝ) : HasDerivAt F (f u) u :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun u => (hF u).continuousAt
  have hneg (s : ℝ) : ∫ t in -s..0, f t = F s := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := s) f 0
    simpa only [zero_sub,neg_zero,he,F] using h.symm
  have hi (s : ℝ) : ∫ t in -s..T-s, f t = F s + F (T-s) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (-s) 0) (hf.intervalIntegrable 0 (T-s)),hneg]
  have hp : ∫ t in (0:ℝ)..T, (T-t)*f t = ∫ u in (0:ℝ)..T, F u := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun t => T - t) (u' := fun _ => -1) (v := F) (v' := f)
      (fun x _ => (hasDerivAt_id' x).const_sub T) (fun x _ => hF x)
      intervalIntegrable_const (hf.intervalIntegrable 0 T)
    have h0 : F 0 = 0 := by simp [F]
    simpa only [sub_self,zero_mul,h0,mul_zero,sub_zero,neg_one_mul,
      intervalIntegral.integral_neg,zero_sub,neg_neg] using h
  have hw (t : ℝ) : 2*(T-t)/T^2 * f t = 2/T^2 * ((T-t)*f t) := by ring
  unfold triangular
  simp_rw [hw,hi]
  rw [intervalIntegral.integral_const_mul,hp,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (g := fun s => F (T-s)) (hc.intervalIntegrable _ _)
      ((show Continuous (fun s => F (T-s)) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]
  ring

/-- A triangular correlation window is exactly the squared norm of
the mean for any strongly continuous unitary group. -/
theorem triangular_mean {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (D : Mbl.Limits.Dynamics E) (x : E) (T : ℝ) :
    triangular (D.autocorrelation x) T = ‖D.mean 0 T x‖^2 := by
  rw [D.mean_square]
  exact triangular_double (D.continuous_autocorrelation x) (D.autocorrelation_neg x) T

variable {K : Type*} [Fintype K] [DecidableEq K] {H X : Matrix K K ℂ}

private theorem orbit_times (H X : Matrix K K ℂ) (s t : ℝ) :
    orbit H X (s+t) = orbit H (orbit H X t) s := by
  have he : propagator H (s+t) = propagator H s * propagator H t := by
    let : NormedAlgebra ℚ (Matrix K K ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
    rw [propagator,propagator,propagator,add_smul]
    exact NormedSpace.exp_add_of_commute
      (((Commute.refl (Complex.I • H)).smul_left s).smul_right t)
  simp only [orbit,mixedOrbit,he,star_mul,mul_assoc]

private theorem shifted_trace (hH : H.IsHermitian) (hX : X.IsHermitian) (s t : ℝ) :
    tracePair (orbit H X s) (orbit H X t) = corr H X (t-s) := by
  have ht (B : Matrix K K ℂ) : (orbit H B s).trace = B.trace := by
    rw [orbit,mixedOrbit,trace_mul_cycle,
      (Unitary.mem_iff.mp (propagator_unitary hH.isSelfAdjoint s)).1,one_mul]
  have he : orbit H X t = orbit H (orbit H X (t-s)) s := by
    rw [← orbit_times,add_sub_cancel]
  rw [tracePair,(orbit_hermitian H hX s).isSelfAdjoint.star_eq,he,
    ← orbit_mul hH.isSelfAdjoint,ht,trace_mul_comm,corr]

private theorem pair_mean (A : Matrix K K ℂ) {F : ℝ → Matrix K K ℂ}
    (hF : Continuous F) (T : ℝ) :
    tracePair A (mean F T) = mean (fun t => tracePair A (F t)) T := by
  let L : Matrix K K ℂ →ₗ[ℝ] ℝ := {
    toFun := tracePair A
    map_add' := by
      intro B C
      simp only [tracePair,mul_add,trace_add,Complex.add_re,add_div]
    map_smul' := by
      intro r B
      simp only [tracePair,mul_smul_comm,trace_smul,Complex.smul_re,
        RingHom.id_apply,smul_eq_mul,mul_div_assoc] }
  exact (mean_map hF L.toContinuousLinearMap T).symm

/-- Finite-dimensional Heisenberg dynamics, in the same normalized
trace as the two-measurement law. -/
theorem triangular_corr (hH : H.IsHermitian) (hX : X.IsHermitian) (T : ℝ) :
    triangular (corr H X) T = hsSq (mean (orbit H X) T) := by
  have hc : Continuous (orbit H X) := continuous_iff_continuousAt.mpr fun t =>
    (mixedOrbit_hasDerivAt hH.isSelfAdjoint H X t).continuousAt
  have hf : Continuous (corr H X) := by
    have hu := hH.eigenvectorUnitary.property
    rw [funext (corr_eq_cos_sum hu (coords_spectral hH) hX)]
    fun_prop
  have he (t : ℝ) : corr H X (-t) = corr H X t := by
    have h := tracePair_comm (orbit H X t) (orbit H X 0)
    simpa only [shifted_trace hH hX,zero_sub,sub_zero] using h
  have hi (s : ℝ) : tracePair (mean (orbit H X) T) (orbit H X s) =
      T⁻¹ * ∫ t in -s..T-s, corr H X t := by
    rw [tracePair_comm,pair_mean _ hc,mean,smul_eq_mul]
    simp_rw [shifted_trace hH hX]
    rw [intervalIntegral.integral_comp_sub_right,zero_sub]
  rw [triangular_double hf he]
  change _ = tracePair (mean (orbit H X) T) (mean (orbit H X) T)
  rw [pair_mean _ hc,mean,smul_eq_mul]
  simp_rw [hi]

/-- In the projective charge experiment the memory of the centered
function is the disorder average of the squared normalized
Hilbert–Schmidt norm of its time average. -/
theorem window_eq {I Ξ : Type*} [Fintype I] [MeasurableSpace Ξ]
    {P : I → Matrix K K ℂ} {A : Ξ → Matrix K K ℂ}
    (ν : Measure Ξ) (hA : ∀ ξ, (A ξ).IsHermitian) (hp : Projective P)
    (m : I → ℝ) (T : ℝ) (f : ℝ → ℝ) :
    let B := charge P (f ∘ m)
    window ν A P m T f =
      ∫ ξ, hsSq (mean (orbit (A ξ) (B - normalizedTrace B • (1 : Matrix K K ℂ))) T) ∂ν := by
  have hB := charge_hermitian hp (f ∘ m)
  unfold window
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  exact triangular_corr (hA ξ) (hB.sub (Matrix.isHermitian_one.smul (star_trivial _))) T

end Block

end Mbl.Counting
