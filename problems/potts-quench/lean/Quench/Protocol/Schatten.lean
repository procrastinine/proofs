module

public import Quench.Protocol.TraceBounds

/-!
# Even moments as trace Hölder factors

For a symmetric operator an even trace moment is the corresponding
power sum of absolute eigenvalues. Dividing by a bound on that
moment yields a subprobability vector. Taking powers of real part
one over the moment order then recovers the original operator.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {T : H →ₗ[ℂ] H} {p : ℕ} {C : ℝ}

omit [FiniteDimensional ℂ H] in
theorem eigen_pow {x : H} {a : ℂ} (he : T x = a • x) (n : ℕ) :
    (T^n) x = a^n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_apply_eq_comp,ih,map_smul,he,smul_smul,pow_succ]

theorem trace_even (h : T.IsSymmetric) (hp : Even p) :
    ‖LinearMap.trace ℂ H (T^p)‖ =
      ∑ j, |h.eigenvalues rfl j| ^ p := by
  let e := h.eigenvectorBasis rfl
  let a := h.eigenvalues rfl
  have he (j) : T (e j) = (a j:ℂ) • e j := by
    simpa only [e,a,RCLike.ofReal_eq_complex_ofReal] using h.apply_eigenvectorBasis rfl j
  have hf (j) : ⟪e j,(T^p) (e j)⟫_ℂ = (↑(|a j|^p : ℝ) : ℂ) := by
    rw [eigen_pow (he j),inner_smul_right,hp.pow_abs,ofReal_pow]
    simp
  rw [LinearMap.trace_eq_sum_inner _ e]
  simp only [hf,← ofReal_sum]
  exact Complex.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)

omit [FiniteDimensional ℂ H] in
theorem PowerFactor.coeff_real (A : PowerFactor H) {t : ℝ} (ht : 0 < t) (j : EigenIndex H) :
    A.coeff t j = A.unit j * ((A.weight j ^ t : ℝ) : ℂ) := by
  rcases (A.nonnegative j).eq_or_lt with h|h
  · simp [coeff,h.symm,Real.zero_rpow ht.ne']
  rw [coeff,ite_eq_right h.ne',Real.rpow_def_of_pos h,ofReal_exp,ofReal_mul]

theorem symmetric_power_bound (h : T.IsSymmetric) (hp : Even p) (hn : 0 < p)
    (hc : 0 < C) (hm : ‖LinearMap.trace ℂ H (T^p)‖ ≤ C^p) :
    TraceBound T ((p:ℝ)⁻¹) C := by
  let e := h.eigenvectorBasis rfl
  let a := h.eigenvalues rfl
  let w := fun j => (|a j| / C)^p
  have hw : ∑ j, w j ≤ 1 := by
    rw [trace_even h hp] at hm
    simp only [w,div_pow,← Finset.sum_div]
    exact (div_le_one (by positivity)).mpr hm
  let P : PowerFactor H := {
    basis := e
    weight := w
    unit := fun j => if 0 ≤ a j then 1 else -1
    nonnegative := fun j => by unfold w; positivity
    mass := hw
    bound := fun j => by split <;> simp }
  have ht : 0 < (p:ℝ)⁻¹ := by positivity
  have hu (j) : (C:ℂ) * P.coeff ((p:ℝ)⁻¹ : ℝ) j = a j := by
    rw [PowerFactor.coeff_real P ht]
    change (C:ℂ) * ((if 0 ≤ a j then 1 else -1) * (↑(((|a j|/C)^p)^((p:ℝ)⁻¹) : ℝ) : ℂ)) = _
    rw [Real.pow_rpow_inv_natCast (by positivity) hn.ne']
    by_cases hj : 0 ≤ a j
    · rw [ite_eq_left hj,abs_of_nonneg hj,one_mul,ofReal_div,mul_div_cancel₀ _ (ofReal_ne_zero.mpr hc.ne')]
    rw [ite_eq_right hj,abs_of_neg (lt_of_not_ge hj),ofReal_div,ofReal_neg]
    field [ofReal_ne_zero.mpr hc.ne']
  have he : T = (C:ℂ) • P.op ((p:ℝ)⁻¹ : ℝ) := by
    apply e.toBasis.ext
    intro j
    rw [OrthonormalBasis.coe_toBasis,LinearMap.smul_apply]
    change T (e j) = (C:ℂ) • spectralMap e (P.coeff _) (e j)
    rw [spectralMap_basis,smul_smul,hu]
    simpa only [e,a,RCLike.ofReal_eq_complex_ofReal] using h.apply_eigenvectorBasis rfl j
  have hf := (TraceBound.factor P (z := ((p:ℝ)⁻¹ : ℝ)) (by rw [ofReal_re]; exact ht.le)).smul C
  rwa [← he,Complex.norm_of_nonneg hc.le,mul_one,ofReal_re] at hf

end Quench.Protocol
end
