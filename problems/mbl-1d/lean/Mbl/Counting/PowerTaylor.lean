module

public import Mbl.Counting.PowerPairing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Second-order bounds in normalized trace norms

The scalar remainder on the imaginary axis is quadratic for every
real argument. Diagonalizing the measured energy gives the same
estimate in mean square using its fourth moment. A tracial Hölder
bound permits multiplication by a second, noncommuting phase.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.Power

open Matrix Finset MeasureTheory Mbl.Memory
open scoped Matrix.Norms.L2Operator

open Mbl.LateTime

variable {K : Type*} [Fintype K] {M L U : Matrix K K ℂ}

/-- Absolute value of the second-order remainder with no spectral cutoff. -/
theorem scalar_taylor (x : ℝ) :
    ‖Complex.exp (↑x * Complex.I) - 1 - ↑x * Complex.I‖ ≤ x^2/2 := by
  let f (t : ℝ) := (↑(t*x) : ℂ)*Complex.I
  let g (t : ℝ) := (Complex.exp (f t) - 1) * (↑x * Complex.I)
  have hd (t : ℝ) : HasDerivAt (fun y => Complex.exp (f y) - 1 - f y) (g t) t := by
    have h : HasDerivAt f (↑x * Complex.I) t := by
      simpa [f] using (((hasDerivAt_id' t).mul_const x).ofReal_comp.mul_const Complex.I)
    unfold g
    rw [sub_mul,one_mul]
    exact (h.cexp.sub_const 1).sub h
  have hg : Continuous g := by unfold g f; fun_prop
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (fun t _ => hd t) (hg.intervalIntegrable _ _)
  have h2 : ‖∫ t in (0:ℝ)..1, g t‖ ≤ ∫ t in (0:ℝ)..1, t*x^2 := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun t ht => ?_) ((by fun_prop :
        Continuous (fun t : ℝ => t*x^2)).intervalIntegrable _ _)
    unfold g f
    rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      mul_comm _ Complex.I]
    refine (mul_le_mul_of_nonneg_right Real.norm_exp_I_mul_ofReal_sub_one_le
      (norm_nonneg x)).trans_eq ?_
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos ht.1,Real.norm_eq_abs,
      mul_assoc,← sq,sq_abs]
  rw [h1,intervalIntegral.integral_mul_const,integral_id] at h2
  simpa [f,div_eq_inv_mul] using h2

/-- Hilbert–Schmidt triangle inequality in normalized trace. -/
theorem sub_cost (A B : Matrix K K ℂ) :
    Real.sqrt (hsSq (A-B)) ≤ Real.sqrt (hsSq A) + Real.sqrt (hsSq B) := by
  rw [sqrt_hsSq,sqrt_hsSq,sqrt_hsSq,← add_div]
  exact div_le_div_of_nonneg_right (frobenius_sub _ _) (by positivity)

theorem add_cost (A B : Matrix K K ℂ) :
    Real.sqrt (hsSq (A+B)) ≤ Real.sqrt (hsSq A) + Real.sqrt (hsSq B) := by
  rw [sqrt_hsSq,sqrt_hsSq,sqrt_hsSq,← add_div]
  exact div_le_div_of_nonneg_right (frobenius_add _ _) (by positivity)

theorem smul_cost (z : ℂ) (A : Matrix K K ℂ) :
    Real.sqrt (hsSq (z • A)) = ‖z‖ * Real.sqrt (hsSq A) := by
  rw [← Real.sqrt_sq (norm_nonneg z),← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  rw [hsSq,hsSq,star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,
    Complex.star_def,Complex.conj_mul',trace_smul,smul_eq_mul,← Complex.ofReal_pow,Complex.re_ofReal_mul,
    ← mul_div_assoc]

/-- Hölder's inequality for two arbitrary factors with fourth moments. -/
theorem product_cost (A B : Matrix K K ℂ) :
    hsSq (A*B) ≤ Real.sqrt (hsSq (star A*A)) * Real.sqrt (hsSq (B*star B)) := by
  refine le_trans ?_ (trace_cs (star A*A) (B*star B))
  apply le_trans _ (Complex.re_le_norm _)
  rw [hsSq,tau,← Complex.ofReal_natCast,Complex.div_ofReal_re,star_mul,
    mul_assoc (star B),trace_mul_comm (star B)]
  simp only [mul_assoc,le_refl]

variable [DecidableEq K]

private lemma compare_diag (f g : K → ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i, ‖f i‖ ≤ c * ‖g i‖) :
    Real.sqrt (hsSq (diagonal f)) ≤ c * Real.sqrt (hsSq (diagonal g)) := by
  rw [sqrt_hsSq,sqrt_hsSq,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← sq_le_sq₀ (frobenius_nonneg _) (mul_nonneg hc (frobenius_nonneg _)),
    mul_pow,frobenius_diagonal,frobenius_diagonal,Finset.mul_sum]
  exact sum_le_sum fun i _ => (pow_le_pow_left₀ (norm_nonneg _) (h i) 2).trans_eq (mul_pow _ _ _)

private lemma coords_scale (U M : Matrix K K ℂ) (z : ℂ) :
    coords U (z • M) = z • coords U M := by
  rw [coords,coords,mul_smul_comm,smul_mul_assoc]

/-- The quadratic error on a single phase is controlled by the fourth
moment of the generator. -/
theorem phase_taylor (hm : M.IsHermitian) (h : ℝ) :
    Real.sqrt (hsSq (propagator M h - 1 - (↑h * Complex.I) • M)) ≤
      h^2 / 2 * Real.sqrt (hsSq (M^2)) := by
  have hv := hm.eigenvectorUnitary.property
  rw [← coords_hsSq hv,← coords_hsSq hv (M^2),coords_sub,coords_sub,
    coords_propagator hv,coords_one hv,coords_scale,pow_two M,coords_mul hv,
    coords_spectral hm,propagator_realDiag,realDiag,← diagonal_smul,
    ← diagonal_one,diagonal_sub,diagonal_sub,diagonal_mul_diagonal]
  refine compare_diag _ _ _ (by positivity) fun i => ?_
  rw [Pi.smul_apply,smul_eq_mul,show (↑h * Complex.I * ↑(hm.eigenvalues i) : ℂ) =
      ↑(h * hm.eigenvalues i)*Complex.I by push_cast; ring]
  refine (scalar_taylor _).trans_eq ?_
  rw [norm_mul,Complex.norm_real,← sq,Real.norm_eq_abs,sq_abs,mul_pow]
  ring

/-- Fourth-moment control on removing a phase. -/
theorem phase_fourth (hm : M.IsHermitian) (h : ℝ) :
    Real.sqrt (hsSq ((propagator M h - 1) * star (propagator M h - 1))) ≤
      h^2 * Real.sqrt (hsSq (M^2)) := by
  have hv := hm.eigenvectorUnitary.property
  rw [← coords_hsSq hv,← coords_hsSq hv (M^2),coords_mul hv,coords_star,
    coords_sub,coords_propagator hv,coords_one hv,pow_two M,coords_mul hv,
    coords_spectral hm,propagator_realDiag,realDiag,← diagonal_one,diagonal_sub,
    star_eq_conjTranspose,diagonal_conjTranspose,diagonal_mul_diagonal,diagonal_mul_diagonal]
  refine compare_diag _ _ _ (sq_nonneg h) fun i => ?_
  rw [Pi.star_apply,norm_mul,norm_star,← sq,mul_comm _ Complex.I]
  refine (pow_le_pow_left₀ (norm_nonneg _) Real.norm_exp_I_mul_ofReal_sub_one_le 2).trans_eq ?_
  rw [norm_mul,norm_mul,Complex.norm_real,← sq,mul_pow,Real.norm_eq_abs,sq_abs]

/-- A first-order phase error beside another observable costs only
the product of the two fourth norms, with no commutativity assumption. -/
theorem removing_phase (hm : M.IsHermitian) (hl : L.IsHermitian) (h : ℝ) :
    Real.sqrt (hsSq (M * (propagator L h - 1))) ≤
      |h| * Real.sqrt (Real.sqrt (hsSq (M^2)) * Real.sqrt (hsSq (L^2))) := by
  have hc := product_cost M (propagator L h - 1)
  rw [hm.isSelfAdjoint.star_eq,← pow_two] at hc
  refine (Real.sqrt_le_sqrt (hc.trans
    (mul_le_mul_of_nonneg_left (phase_fourth hl h) (Real.sqrt_nonneg _)))).trans_eq ?_
  rw [mul_left_comm,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

/-- The coefficient of the error bound in the remote two-phase test.
For generators with fourth moments of order s² it is of order s. -/
def taylorCost (M L : Matrix K K ℂ) :=
    Real.sqrt (hsSq (M^2)) + 2 * Real.sqrt (Real.sqrt (hsSq (M^2)) * Real.sqrt (hsSq (L^2)))

/-- The primary rotation and the compensating rotation may involve
different, noncommuting half-chain energies. The bound holds for every
unitary evolution U, every phase h and both signs of time. -/
theorem remote_taylor (hu : U ∈ unitary (Matrix K K ℂ))
    (hm : M.IsHermitian) (hl : L.IsHermitian) (h : ℝ) :
    Real.sqrt (hsSq (remote U (propagator M h) (propagator L (-h)) -
      (↑h * Complex.I) • (coords (star U) M-M))) ≤ h^2 * taylorCost M L := by
  let W := star U
  let Y := propagator L (-h)
  let z := (↑h * Complex.I : ℂ)
  let R := propagator M h - 1 - z • M
  have hw : W ∈ unitary (Matrix K K ℂ) := Unitary.star_mem hu
  have hy : Y ∈ unitary (Matrix K K ℂ) := propagator_unitary hl.isSelfAdjoint (-h)
  have hr : Real.sqrt (hsSq R) ≤ h^2 / 2 * Real.sqrt (hsSq (M^2)) := phase_taylor hm h
  have hM := removing_phase (coords_hermitian W hm) hl (-h)
  rw [abs_neg] at hM
  have hs : (coords W M)^2 = coords W (M^2) := by rw [pow_two,pow_two,coords_mul hw]
  rw [hs,coords_hsSq hw] at hM
  have hL := removing_phase hm hl (-h)
  rw [abs_neg] at hL
  have he : remote U (propagator M h) Y - z • (coords W M-M) =
      (coords W R-R)*Y + z • (coords W M*(Y-1)-M*(Y-1)) := by
    change (coords W (propagator M h) - propagator M h)*Y - _ = _
    unfold R
    rw [coords_sub,coords_sub,coords_one hw,coords_scale]
    simp only [sub_mul,mul_sub,mul_one,smul_sub,smul_mul_assoc]
    abel
  change Real.sqrt (hsSq (remote U (propagator M h) Y - z • (coords W M-M))) ≤ _
  rw [he]
  refine (add_cost _ _).trans ?_
  rw [hsSq_mul_unitary hy,smul_cost,show ‖z‖ = |h| by simp [z]]
  refine (add_le_add (sub_cost _ _) (mul_le_mul_of_nonneg_left (sub_cost _ _)
    (abs_nonneg h))).trans ?_
  rw [coords_hsSq hw]
  refine (add_le_add (add_le_add hr hr)
    (mul_le_mul_of_nonneg_left (add_le_add hM hL) (abs_nonneg h))).trans_eq ?_
  unfold taylorCost
  linear_combination 2 * Real.sqrt (Real.sqrt (hsSq (M^2)) * Real.sqrt (hsSq (L^2))) *
    sq_abs h

/-- Taylor expansion after pairing with an arbitrary current. -/
theorem remote_test (hu : U ∈ unitary (Matrix K K ℂ))
    (hm : M.IsHermitian) (hl : L.IsHermitian) (h : ℝ) (J : Matrix K K ℂ) :
    ‖tau (J*remote U (propagator M h) (propagator L (-h))) -
      (↑h * Complex.I) * tau (J*(coords (star U) M-M))‖ ≤
      Real.sqrt (hsSq J) * (h^2 * taylorCost M L) := by
  rw [← tau_smul,← mul_smul_comm,← tau_sub,← mul_sub]
  exact (trace_cs _ _).trans (mul_le_mul_of_nonneg_left
    (remote_taylor hu hm hl h) (Real.sqrt_nonneg _))

/-- The linear term vanishes under trace, so the scalar correction is quadratic. -/
theorem remote_mean [Nonempty K] (hu : U ∈ unitary (Matrix K K ℂ))
    (hm : M.IsHermitian) (hl : L.IsHermitian) (h : ℝ) :
    ‖tau (remote U (propagator M h) (propagator L (-h)))‖ ≤ h^2 * taylorCost M L := by
  have he : hsSq (1 : Matrix K K ℂ) = 1 := by
    rw [hsSq,star_one,one_mul,trace_one,Complex.natCast_re,div_self (by positivity)]
  have ht := remote_test hu hm hl h 1
  rwa [one_mul,one_mul,tau_sub,tau_coords (Unitary.star_mem hu),
    sub_self,mul_zero,sub_zero,he,Real.sqrt_one,one_mul] at ht

end Mbl.Counting.Power
