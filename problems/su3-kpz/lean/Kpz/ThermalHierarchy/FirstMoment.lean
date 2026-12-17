import Kpz.ThermalTransport.Charge

/-!
# The first moment of the thermal spin correlation

Charge conservation makes the spatially integrated current-spin pairing
independent of time. The derivative of the signed first moment is exactly
that pairing. These statements hold for the thermal representation also
when the generator of time evolution differs from the Gibbs Hamiltonian.
-/

noncomputable section

open Kpz.Setting Filter Set
open scoped Topology InnerProductSpace ComplexConjugate

namespace Kpz.ThermalTransport

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {E : Equilibrium H}

namespace Equilibrium

variable (E) {a b v : H}

def first (a b : H) (t : ℝ) :=
  ∑' x : ℤ, (x:ℂ) * ⟪a,E.T x (E.U t b)⟫_ℂ

lemma first_weight (x : ℤ) : ‖(x:ℂ)‖ ≤ 1 + (x:ℝ)^2 := by
  rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
  nlinarith [sq_nonneg (|(x:ℝ)| - 1),sq_abs (x:ℝ)]

theorem first_summable (ha : a ∈ E.core) (hb : b ∈ E.core) (t : ℝ) :
    Summable (fun x : ℤ => (x:ℂ) * ⟪a,E.T x (E.U t b)⟫_ℂ) := by
  refine Summable.of_norm_bounded (E.summable_weighted ha hb t) fun x => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (first_weight _) (norm_nonneg _)

theorem first_deriv (ha : a ∈ E.core) (hb : b ∈ E.core) (hv : v ∈ E.core)
    (hd : ∀ t, HasDerivAt (fun s => E.U s b) (E.U t v) t) (t : ℝ) :
    HasDerivAt (E.first a b) (E.first a v t) t := by
  obtain ⟨f,hf,h⟩ := E.decay a ha v hv (|t|+1)
  have ht : t ∈ Ioo (-(|t|+1)) (|t|+1) := by rw [mem_Ioo,← abs_lt]; linarith
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun x : ℤ => fun t => (x:ℂ) * ⟪a,E.T x (E.U t b)⟫_ℂ)
    (g' := fun x : ℤ => fun t => (x:ℂ) * ⟪a,E.T x (E.U t v)⟫_ℂ)
    hf isOpen_Ioo isPreconnected_Ioo (fun x s _ => ?_)
    (fun x s hs => ?_) ht (E.first_summable ha hb t) ht
  · have h₂ := ((E.T x).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hd s)
    simpa using ((hasDerivAt_const s a).inner ℂ h₂).const_mul (x:ℂ)
  · rw [norm_mul]
    exact mul_le_mul (first_weight x) (h x s (abs_lt.mpr hs).le) (norm_nonneg _) (by positivity)

theorem first_difference (ha : a ∈ E.core) (hb : b ∈ E.core) (t : ℝ) :
    E.first a (E.T (-1) b - b) t = E.phi a b 0 t := by
  have he : E.first a (E.T (-1) b) t = E.first a b t + E.phi a b 0 t := by
    unfold first phi
    rw [← (E.first_summable ha hb t).tsum_add (E.summable_phi ha hb 0 t),
      ← (Equiv.addRight (1:ℤ)).tsum_eq (fun x => (x:ℂ) * ⟪a,E.T x (E.U t (E.T (-1) b))⟫_ℂ)]
    refine tsum_congr fun x => ?_
    simp only [Equiv.coe_addRight,← E.commute,E.add,add_neg_cancel_right,Int.cast_add,
      Int.cast_one]
    simp [ph,add_mul]
  rw [← add_sub_cancel_right (E.phi a b 0 t) (E.first a b t), add_comm _ (E.first a b t),
    ← he]
  unfold first
  rw [← (E.first_summable ha (E.shift (-1) b hb) t).tsum_sub (E.first_summable ha hb t)]
  exact tsum_congr fun x => by rw [map_sub,map_sub,inner_sub_right,mul_sub]

theorem mass_difference (ha : a ∈ E.core) (hb : b ∈ E.core) (t : ℝ) :
    E.phi (E.T (-1) a - a) b 0 t = 0 := by
  have h : E.phi (E.T (-1) a - a) b 0 t = E.phi (E.T (-1) a) b 0 t - E.phi a b 0 t := by
    unfold phi
    rw [← (E.summable_phi (E.shift (-1) a ha) hb 0 t).tsum_sub (E.summable_phi ha hb 0 t)]
    exact tsum_congr fun x => by rw [inner_sub_left,mul_sub]
  rw [h,E.phi_T_left]
  simp [ph]

end Equilibrium

namespace Charge

variable (A : Charge E)

theorem ward_deriv (t : ℝ) :
    HasDerivAt (fun s => E.U s A.q) (E.U t (E.T (-1) A.j - A.j)) t := by
  rw [map_sub,← E.commute]
  exact A.equation t

theorem constant_current (t : ℝ) :
    E.phi A.q A.j 0 t = E.phi A.q A.j 0 0 := by
  have hd (s : ℝ) : HasDerivAt (E.phi A.q A.j 0) 0 s := by
    have h := E.deriv_left A.current A.spin
      (E.core.sub_mem (E.shift (-1) _ A.current) A.current) A.ward_deriv 0 s
    rwa [E.mass_difference A.current A.current,neg_zero] at h
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0

theorem first_affine (t : ℝ) :
    E.first A.q A.q t = E.first A.q A.q 0 + (t:ℂ) * E.phi A.q A.j 0 0 := by
  let J := E.phi A.q A.j 0 0
  have hd (s : ℝ) : HasDerivAt (E.first A.q A.q) J s := by
    have h := E.first_deriv A.spin A.spin
      (E.core.sub_mem (E.shift (-1) _ A.current) A.current) A.ward_deriv s
    rwa [E.first_difference A.spin A.current,A.constant_current] at h
  have hz (s : ℝ) : HasDerivAt (fun u => E.first A.q A.q u - (u:ℂ) * J) 0 s := by
    simpa using (hd s).fun_sub (Complex.ofRealCLM.hasDerivAt.mul_const J)
  have he := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt)
    (fun s => (hz s).deriv) t 0
  exact sub_eq_iff_eq_add.mp (by simpa only [Complex.ofReal_zero,zero_mul,sub_zero] using he)

/-- Static susceptibility pairing with the current, with the same
normalization as the symmetrized first spatial moment. -/
def drift := ∑' x : ℤ, (⟪A.q,E.T x A.j⟫_ℂ).re

theorem drift_eq : (E.phi A.q A.j 0 0).re = A.drift := by
  unfold Equilibrium.phi
  rw [Complex.re_tsum (E.summable_phi A.spin A.current 0 0)]
  simp [drift,ph,E.time_zero]

theorem re_first (t : ℝ) :
    (E.first A.q A.q t).re = ∑' x : ℤ, (x:ℝ) * A.correlation.C t x := by
  unfold Equilibrium.first
  rw [Complex.re_tsum (E.first_summable A.spin A.spin t)]
  refine tsum_congr fun x => ?_
  rw [← Complex.ofReal_intCast,Complex.re_ofReal_mul]
  rfl

theorem re_first_zero : (E.first A.q A.q 0).re = 0 := by
  have he (x : ℤ) : A.correlation.C 0 x = A.correlation.C 0 (-x) := by
    simpa only [A.dynamics.stationary] using A.dynamics.re_shift x
      (A.dynamics.spin 0) (A.dynamics.spin 0)
  have hz : (E.first A.q A.q 0).re = -(E.first A.q A.q 0).re := by
    rw [A.re_first,← tsum_neg,← (Equiv.neg ℤ).tsum_eq (fun x : ℤ => (x:ℝ) * A.correlation.C 0 x)]
    exact tsum_congr fun x => by rw [Equiv.neg_apply,Int.cast_neg,neg_mul,← he]
  linarith

theorem first_moment (t : ℝ) :
    ∑' x : ℤ, (x:ℝ) * A.correlation.C t x = t * A.drift := by
  rw [← A.re_first,A.first_affine,Complex.add_re,A.re_first_zero,zero_add,
    Complex.re_ofReal_mul,A.drift_eq]

end Charge

end Kpz.ThermalTransport
