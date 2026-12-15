module

public import Kpz.Profile.WavePainleveEvolutionLogEdge
public import Kpz.Profile.WavePainleveEvolutionLogFlow

/-!
# The family of potential KP-II solutions

The part independent of the affine factor cancels by the Hamiltonian
identity. The linear part is the linearized potential equation. The
remaining terms cancel by the evolution and square identities for g.
-/

@[expose] public section

noncomputable section

namespace Kpz.Profile.Painleve.Evolution

private lemma cancel {L N P Q c u p gₜ gₓ g₃ g₄ gₜᵣ gₓₓ : ℝ}
    (h₀ : L + (-Q)^2/2 + N/12 + P = 0)
    (h₁ : gₜᵣ + g₄/12 - Q * p + gₓₓ = 0)
    (h₂ : gₜ + g₃/3 = 2*Q*u)
    (h₃ : p^2/4 - gₓ^2 = Q*u^2) :
    (L + c*gₜᵣ - c^2*gₜ*u) + (-Q + c*p - c^2*u^2)^2/2 +
      (N + c*g₄ - c^2*(4*u*g₃ + 3*p^2) + 12*c^3*u^2*p - 6*c^4*u^4)/12 +
      (P + c*gₓₓ - c^2*gₓ^2) = 0 := by
  linear_combination h₀ + c*h₁ - (c^2*u)*h₂ + c^2*h₃

variable {T : Tilt} {H F : ℝ → ℝ} {A B t : ℝ}
  (hw : Weight T.q 1 H F) (ht : 0 < t) (x r : ℝ)

include hw ht

/-- All nonnegative combinations, including the stationary endpoint,
solve the potential KP-II equation in the physical coordinates. -/
theorem potential_equation (h : Admissible A B) :
    potentialKP (logTau T F A B) t x r = 0 := by
  have hf : iteratedDeriv 4 (logTau T F A B t x) r =
      deriv (deriv (phi T F A B t x)) r := by
    rw [iteratedDeriv_succ,iteratedDeriv_succ]
    rfl
  have hp := pair_evolution T ht x r
  rw [g_first T ht x] at hp
  have hl := linearized_equation T ht x r
  rw [g_second T ht x] at hl
  rw [potentialKP,hf,(log_fourth hw h ht x r).deriv,(log_mixed hw h ht x r).deriv,
    ← show phi T F A B t x r = iteratedDeriv 2 (logTau T F A B t x) r from rfl,
    phi_value hw ht x r (h.pos ht x r T),iteratedDeriv_succ (n:=1),iteratedDeriv_one,
    (log_transverse hw h ht x r).deriv]
  refine cancel ?_ hl hp (pair_square T ht x r)
  have ha := a_pos ht
  rw [hamiltonian T.scalar hw (s t x r),Q]
  field_simp
  ring

theorem finite_potential {b : ℝ} (hb : 0 ≤ b) :
    potentialKP (logTau T F 1 b) t x r = 0 :=
  potential_equation hw ht x r (finite_parameter hb)

theorem stationary_potential : potentialKP (logTau T F 0 1) t x r = 0 :=
  potential_equation hw ht x r stationary_parameter

/-- At the stationary endpoint the derivative in the auxiliary
coordinate is the derivative of the weighted edge primitive. -/
theorem stationary_derivative :
    HasDerivAt (tau T F 0 1 t x)
      (deriv (fun z => F z*T.G |y t x| z) (s t x r)) r := by
  have hd := (hw.second _).mul (edge_G T (y t x) (s t x r))
  have hp := (hd.comp r (s_auxiliary x r t)).const_mul (a t)
  refine (hp.congr_of_eventuallyEq ?_).congr_deriv ?_
  · exact .of_forall fun z => by
      simp only [tau,g,Function.comp_apply,Pi.mul_apply,one_mul,zero_add]
      ring
  have ha := a_pos ht
  rw [show deriv (fun z => F z*T.G |y t x| z) (s t x r) =
      H (s t x r)*F (s t x r)*T.G |y t x| (s t x r) +
      F (s t x r)*T.P |y t x| (s t x r) from hd.deriv]
  field_simp

end Kpz.Profile.Painleve.Evolution
