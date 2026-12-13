module

public import Squeezing.ThermalTail
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Rotation symmetry before the thermodynamic limit

When the Hamiltonian preserves the axial charge, the two planar directions
have equal thermal second moments. This holds for arbitrary interactions.
-/

noncomputable section
namespace Squeezing.GibbsSymmetry
open ChainOperators HybridGibbs Conjecture

variable {N : ℕ}

theorem cyclic (A B : Op N) : basisTrace (A*B) = basisTrace (B*A) := by
  rw [trace_eq,trace_eq]
  exact LinearMap.trace_mul_comm ℂ A.toLinearMap B.toLinearMap

theorem trace_sub (A B : Op N) : basisTrace (A-B) = basisTrace A - basisTrace B := by
  simp [basisTrace,Finset.sum_sub_distrib]

theorem trace_add (A B : Op N) : basisTrace (A+B) = basisTrace A + basisTrace B := by
  simp [basisTrace,Finset.sum_add_distrib]

theorem trace_smul (a : ℂ) (A : Op N) : basisTrace (a • A) = a * basisTrace A := by
  simp [basisTrace,Finset.mul_sum]

theorem gibbs_add (H A B : Op N) (β : ℝ) :
    gibbs H (A+B) β = gibbs H A β + gibbs H B β := by
  simp only [gibbs,mul_add,trace_add,add_div,Complex.add_re]

theorem gibbs_sub (H A B : Op N) (β : ℝ) :
    gibbs H (A-B) β = gibbs H A β - gibbs H B β := by
  simp only [gibbs,mul_sub,trace_sub,sub_div,Complex.sub_re]

theorem mul_scalar (A B : Op N) (a : ℂ) : A * (a • B) = a • (A*B) := by
  apply ContinuousLinearMap.ext; intro v
  exact map_smul A a (B v)

theorem scalar_mul (A B : Op N) (a : ℂ) : (a • A) * B = a • (A*B) := rfl

theorem scalar_sub (A B : Op N) (a : ℂ) : a • (A-B) = a • A - a • B := by
  apply ContinuousLinearMap.ext; intro v
  exact smul_sub a (A v) (B v)

theorem gibbs_smul (H A : Op N) (β c : ℝ) :
    gibbs H ((c:ℂ) • A) β = c * gibbs H A β := by
  simp only [gibbs,mul_scalar,trace_smul,mul_div_assoc,Complex.re_ofReal_mul]

theorem bracket_zero (H Q A : Op N) (h : Commute H Q) (β : ℝ) :
    let W := NormedSpace.exp ((-β:ℂ) • H)
    basisTrace (W * (A*Q-Q*A)) = 0 := by
  intro W
  have hw : Commute W Q := (HybridQuench.commute_scalar h (-β:ℂ)).exp_left
  rw [mul_sub,trace_sub,←mul_assoc,cyclic _ Q,←mul_assoc,hw.symm.eq,mul_assoc,sub_self]

theorem equal_moments (H X Y Q : Op N) (h : Commute H Q)
    (hx : Q*X-X*Q = Complex.I • Y) (hy : Y*Q-Q*Y = Complex.I • X) (β : ℝ) :
    gibbs H (X^2) β = gibbs H (Y^2) β := by
  have hcomm : X*Y*Q-Q*(X*Y) = Complex.I • (X^2-Y^2) := calc
    _ = X*(Y*Q-Q*Y) - (Q*X-X*Q)*Y := by simp only [mul_sub,sub_mul,mul_assoc]; abel
    _ = _ := by rw [hx,hy,mul_scalar,scalar_mul,←scalar_sub,sq,sq]
  have ha := bracket_zero H Q (X*Y) h β
  dsimp only at ha
  rw [hcomm,mul_scalar,trace_smul,mul_eq_zero] at ha
  have ht := ha.resolve_left Complex.I_ne_zero
  rw [mul_sub,trace_sub,sub_eq_zero] at ht
  simp only [gibbs,ht]

theorem planar_twice (H : Op N) (h : Commute H (jz N)) (β : ℝ) :
    gibbs H (planar N) β = 2 * gibbs H ((jx N)^2) β := by
  obtain ⟨_,hy,hx⟩ := HybridCasimir.spin_algebra N
  rw [planar,gibbs_add,←equal_moments _ _ _ _ h hx hy,two_mul]

theorem hot_planar (hN : 64 ≤ N) (H : Op N) (hH : H.toLinearMap.IsSymmetric)
    (hz : Commute H (jz N)) {β L U : ℝ} (hβ : 0 ≤ β) (hwidth : β*(U-L) ≤ N/32)
    (h : ∀ v, ‖v‖=1 → L ≤ GuardHilbert.expval H v ∧ GuardHilbert.expval H v ≤ U) :
    gibbs H (planar N) β ≤ 3*(N:ℝ)^2/16 := by
  rw [planar_twice H hz β]
  linarith only [ThermalTail.hot_x hN H hH hβ hwidth h]

end Squeezing.GibbsSymmetry
