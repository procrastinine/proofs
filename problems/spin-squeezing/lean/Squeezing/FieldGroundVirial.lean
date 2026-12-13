module

public import Squeezing.FieldGroundMoment
public import Squeezing.FieldGroundCentral

@[expose] public section

/-!
# Virial identity for a rotational magnet with a charge penalty

In a ground state of K + a Q² − h X, the mixed energy of Yψ and Qψ
can be evaluated from either side. This relates the two transverse
second moments to the magnetization tested in Qψ. An energy comparison
on that same vector gives a bound on the axial second moment.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators HybridCasimir Conjecture ChargeTorque
open scoped InnerProductSpace

section Algebra
variable {R : Type*} [Ring R] [Algebra ℂ R]

private theorem rotated_first (K X Y Q : R) (a : ℝ) (hk : Commute K Y)
    (hy : Y*Q-Q*Y = Complex.I • X) :
    (K + (a:ℂ) • Q^2)*Y-Y*(K + (a:ℂ) • Q^2) =
      -(((a:ℂ)*Complex.I) • (Q*X+X*Q)) := by
  have hz : Q*Y-Y*Q = Complex.I • (-X) := by rw [smul_neg, ←hy]; abel
  rw [ChargeTorque.first K Y (-X) Q a hk hz, mul_neg, neg_mul, ←neg_add, smul_neg]

private theorem rotated_second (K X Y Q : R) (a : ℝ) (hk : Commute K Y)
    (hx : X*Y-Y*X = Complex.I • Q) (hy : Y*Q-Q*Y = Complex.I • X) :
    Y*((K + (a:ℂ) • Q^2)*Y-Y*(K + (a:ℂ) • Q^2)) -
      ((K + (a:ℂ) • Q^2)*Y-Y*(K + (a:ℂ) • Q^2))*Y =
      ((2*a:ℝ):ℂ) • (X^2-Q^2) := by
  have hz : Q*Y-Y*Q = Complex.I • (-X) := by rw [smul_neg, ←hy]; abel
  have hxy : Y*(-X)-(-X)*Y = Complex.I • Q := by rw [mul_neg, neg_mul, ←hx]; abel
  rw [ChargeTorque.first K Y (-X) Q a hk hz, ChargeTorque.second Y (-X) Q a hxy hz, neg_sq]

end Algebra

variable {N : ℕ} {K : Op N} {E e h a : ℝ} {ψ : Space N}

theorem y_double (hk : Rotational K) (a : ℝ) (ψ : Space N) :
    expval (comm (jy N) (comm (system K a) (jy N))) ψ =
      2*a*(‖jx N ψ‖^2 - ‖jz N ψ‖^2) := by
  have hd : comm (jy N) (comm (system K a) (jy N)) =
      ((2*a:ℝ):ℂ) • ((jx N)^2-(jz N)^2) :=
    rotated_second K _ _ _ a hk.y (spin_algebra N).1 (spin_algebra N).2.1
  rw [hd]
  change (inner ℂ ψ (((2*a:ℝ):ℂ) • (jx N (jx N ψ)-jz N (jz N ψ)))).re = _
  rw [inner_smul_right, Complex.re_ofReal_mul, inner_sub_right, Complex.sub_re]
  rw [← expval_square (x_symmetric N), ← expval_square (z_symmetric N)]
  rfl

theorem y_transition (hk : Rotational K) (g : Ground (field (system K a) (jx N) h) e ψ) :
    above (field (system K a) (jx N) h) e (Complex.I • jy N ψ) =
      (a:ℂ) • (jz N (jx N ψ) + jx N (jz N ψ)) + (h:ℂ) • jz N ψ := by
  have h₁ : comm (system K a) (jy N) =
      -(((a:ℂ)*Complex.I) • (jz N*jx N+jx N*jz N)) :=
    rotated_first K _ _ _ a hk.y (spin_algebra N).2.1
  have h₂ : jx N (jy N ψ) - jy N (jx N ψ) = Complex.I • jz N ψ :=
    congrArg (fun A : Op N => A ψ) (spin_algebra N).1
  have h₃ : comm (field (system K a) (jx N) h) (jy N) ψ =
      comm (system K a) (jy N) ψ - (h:ℂ) • (Complex.I • jz N ψ) := by
    change system K a (jy N ψ) - (h:ℂ) • jx N (jy N ψ) -
      jy N (system K a ψ - (h:ℂ) • jx N ψ) =
      system K a (jy N ψ) - jy N (system K a ψ) - (h:ℂ) • (Complex.I • jz N ψ)
    rw [map_sub, map_smul, ← h₂, smul_sub]
    abel
  rw [map_smul, transition g, h₃, h₁]
  let w := jz N (jx N ψ) + jx N (jz N ψ)
  change Complex.I • (-(((a:ℂ)*Complex.I) • w) - (h:ℂ) • (Complex.I • jz N ψ)) =
    (a:ℂ) • w + (h:ℂ) • jz N ψ
  rw [smul_sub, smul_neg, ← smul_smul, smul_comm Complex.I (a:ℂ), smul_comm Complex.I (h:ℂ),
    smul_smul Complex.I Complex.I, smul_smul Complex.I Complex.I,
    Complex.I_mul_I, neg_one_smul, neg_one_smul, smul_neg, smul_neg]
  abel

theorem charge_sandwich (ψ : Space N) :
    (inner ℂ (jz N (jx N ψ)) (jz N ψ)).re =
      expval (jx N) (jz N ψ) + expval (jx N) ψ/2 := by
  have hc : comm (jz N) (comm (jx N) (jz N)) = -jx N := by
    rw [← congrArg Neg.neg (spin_frequency N)]
    apply ContinuousLinearMap.ext
    intro v
    change jz N (jx N (jz N v) - jz N (jx N v)) -
      (jx N (jz N (jz N v)) - jz N (jx N (jz N v))) = _
    simp only [TowerIdentity.comm, sub_apply, ContinuousLinearMap.comp_apply, neg_apply, map_sub]
    abel
  have h := energy_identity (x_symmetric N) (z_symmetric N) ψ
  rw [hc] at h
  have hq : inner ℂ (jz N (jx N ψ)) (jz N ψ) =
      inner ℂ (jx N ψ) (jz N (jz N ψ)) := z_symmetric N _ _
  have hr : (inner ℂ (jx N ψ) (jz N (jz N ψ))).re =
      (inner ℂ (jz N (jz N ψ)) (jx N ψ)).re := inner_re_symm (𝕜 := ℂ) _ _
  rw [hq,hr]
  have hn : expval (-jx N) ψ = -expval (jx N) ψ := by
    change (inner ℂ ψ (-(jx N ψ))).re = _
    rw [inner_neg_right, Complex.neg_re]
    rfl
  linarith

theorem virial (hk : Rotational K) (g : Ground (field (system K a) (jx N) h) e ψ) :
    h*‖jy N ψ‖^2 = h*‖jz N ψ‖^2 +
      a*(2*expval (jx N) (jz N ψ) + expval (jx N) ψ/2) := by
  have hs : inner ℂ (above (field (system K a) (jx N) h) e (Complex.I • jy N ψ))
      (jz N ψ) = inner ℂ (Complex.I • jy N ψ)
      (above (field (system K a) (jx N) h) e (jz N ψ)) :=
    above_symmetric g.symmetric e _ _
  have hr : (inner ℂ (jx N (jz N ψ)) (jz N ψ)).re = expval (jx N) (jz N ψ) :=
    inner_re_symm (𝕜 := ℂ) _ _
  rw [← mixed_energy (charge hk a) g, ←hs, y_transition hk g, inner_add_left,
    inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, inner_add_left,
    Complex.add_re, charge_sandwich, hr, norm_square]
  ring

theorem virial_bound_local (hk : Rotational K) (g : Ground (field (system K a) (jx N) h) e ψ)
    (hE : E*‖jz N ψ‖^2 ≤ expval K (jz N ψ)) (ha : 0 ≤ a) :
    (h^2 + 2*a*(E-e))*‖jz N ψ‖^2 + 2*a^2*‖jz N (jz N ψ)‖^2 ≤
      h^2*‖jy N ψ‖^2 + a*h*expval (jx N) ψ/2 := by
  have hq := charge_energy (charge hk a) g
  rw [above_form, field_form, system_energy] at hq
  have hv := virial hk g
  have ht := mul_le_mul_of_nonneg_left hE ha
  linear_combination 2*ht + a * hq - h * hv

end Squeezing.FieldGround
