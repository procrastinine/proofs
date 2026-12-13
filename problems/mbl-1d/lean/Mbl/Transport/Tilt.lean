module

public import Mbl.Memory.Dynamics
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Propagation after conjugating by a charge weight

An invertible weight commutes with the unperturbed Hamiltonian.
The norm of the conjugated perturbation therefore controls the
growth rate in the interaction picture. A second weight can be
used for the actual measurements by bounding two changes of basis.
-/

@[expose] public section
noncomputable section

namespace Mbl.Transport

open Memory

private lemma growth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : ℝ → X} {ε : ℝ} (hd : ∀ s, HasDerivAt f (g s) s)
    (h0 : ‖f 0‖ ≤ 1) (hg : ∀ s, ‖g s‖ ≤ ε * ‖f s‖) (t : ℝ) :
    ‖f t‖ ≤ Real.exp (|t| * ε) := by
  let F := fun s => f (t*s)
  let G := fun s => t • g (t*s)
  have hs (s : ℝ) : HasDerivAt F (G s) s := by
    have hh := (hd (t*s)).scomp s ((hasDerivAt_id' s).const_mul t)
    rw [mul_one] at hh
    exact hh
  have hc : Continuous F := continuous_iff_continuousAt.mpr (fun s => (hs s).continuousAt)
  have hG (s : ℝ) : ‖G s‖ ≤ |t| * ε * ‖F s‖ + 0 := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc, add_zero]
    exact mul_le_mul_of_nonneg_left (hg _) (abs_nonneg _)
  have H := norm_le_gronwallBound_of_norm_deriv_right_le (a := 0) (b := 1)
    hc.continuousOn (fun s _ => (hs s).hasDerivWithinAt)
    (show ‖F 0‖ ≤ 1 by simpa only [F,mul_zero] using h0)
    (fun s _ => hG s) 1 ⟨zero_le_one,le_rfl⟩
  simpa only [F, mul_one, sub_zero, gronwallBound_ε0, one_mul] using H

variable {A : Type*} [CStarAlgebra A] {H₀ E T T' M M' : A} {ε d : ℝ}

private lemma one_norm_le (A : Type*) [CStarAlgebra A] : ‖(1 : A)‖ ≤ 1 := by
  cases subsingleton_or_nontrivial A with
  | inl h => rw [Subsingleton.elim (1:A) 0, norm_zero]; exact zero_le_one
  | inr h => exact CStarRing.norm_one.le

private lemma interaction_norm (hH : IsSelfAdjoint H₀) (T H X : A) (t : ℝ) :
    ‖T * mixedOrbit H H₀ X t‖ = ‖T * propagator H t * X‖ := by
  rw [mixedOrbit, ← mul_assoc, CStarRing.norm_mul_mem_unitary _
    (Unitary.star_mem (propagator_unitary hH t)), ← mul_assoc]

private lemma tilt_difference (hc : Commute H₀ T) (hl : T*T' = 1) (hr : T'*T = 1) (E : A) :
    (H₀+E)*T' - T'*H₀ = T' * (T*E*T') := by
  have hh : H₀*T' = T'*H₀ := calc
    _ = (T'*T)*H₀*T' := by rw [hr, one_mul]
    _ = T'*(T*H₀)*T' := by rw [mul_assoc T' T H₀]
    _ = T'*(H₀*T)*T' := by rw [hc.eq]
    _ = _ := by simp only [mul_assoc, hl, mul_one]
  rw [add_mul, hh, add_sub_cancel_left, ← mul_assoc, ← mul_assoc, hr, one_mul]

/-- The unperturbed dynamics is unitary. Only the tilted norm of E
is needed, even when E itself is not self-adjoint. -/
theorem tilted_propagator (hH : IsSelfAdjoint H₀) (hc : Commute H₀ T)
    (hl : T*T' = 1) (hr : T'*T = 1) (he : ‖T*E*T'‖ ≤ ε) (t : ℝ) :
    ‖T * propagator (H₀+E) t * T'‖ ≤ Real.exp (|t| * ε) := by
  let F := fun s => T * mixedOrbit (H₀+E) H₀ T' s
  let G := fun s => T * mixedOrbit (H₀+E) H₀ (Complex.I • ((H₀+E)*T' - T'*H₀)) s
  have hd (s : ℝ) : HasDerivAt F (G s) s :=
    (mixedOrbit_hasDerivAt hH (H₀+E) T' s).const_mul T
  have h0 : ‖F 0‖ ≤ 1 := by
    rw [show F 0 = 1 by simp [F, hl]]
    exact one_norm_le _
  have hg (s : ℝ) : ‖G s‖ ≤ ε * ‖F s‖ := by
    unfold G F
    rw [interaction_norm hH, interaction_norm hH, mul_smul_comm, norm_smul, Complex.norm_I,
      one_mul, tilt_difference hc hl hr, ← mul_assoc, mul_comm ε]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  rw [← interaction_norm hH]
  exact growth hd h0 hg t

theorem tilted_propagator_change (hH : IsSelfAdjoint H₀) (hc : Commute H₀ T)
    (hl : T*T' = 1) (hr : T'*T = 1) (he : ‖T*E*T'‖ ≤ ε)
    (hL : ‖M*T'‖ ≤ Real.exp (d/2)) (hR : ‖T*M'‖ ≤ Real.exp (d/2)) (t : ℝ) :
    ‖M * propagator (H₀+E) t * M'‖ ≤ Real.exp (d + |t| * ε) := by
  let P := propagator (H₀+E) t
  have hh : M*P*M' = (M*T') * (T*P*T') * (T*M') := by
    rw [mul_assoc M T', ← mul_assoc T' (T*P), ← mul_assoc T' T, hr, one_mul,
      mul_assoc M (P*T'), mul_assoc P T', ← mul_assoc T' T, hr, one_mul, mul_assoc]
  rw [hh, show d + |t| * ε = d/2 + |t| * ε + d/2 by ring, Real.exp_add, Real.exp_add]
  refine (norm_mul_le _ _).trans (mul_le_mul ?_ hR (norm_nonneg _) (by positivity))
  exact (norm_mul_le _ _).trans (mul_le_mul hL (tilted_propagator hH hc hl hr he t)
    (norm_nonneg _) (Real.exp_pos _).le)

open NormedSpace

variable {Q Qloc Qfar : A} {L s : ℝ}

lemma exp_tilt_norm (Q : A) (s : ℝ) : ‖exp (s • Q)‖ ≤ Real.exp (|s| * ‖Q‖) := by
  apply growth (f := fun t => exp (t • Q)) (g := fun t => Q * exp (t • Q))
    (fun t => hasDerivAt_exp_smul_const' Q t)
  · rw [zero_smul, exp_zero]
    exact one_norm_le _
  exact fun t => norm_mul_le _ _

lemma exp_tilt_cancel (Q : A) (s : ℝ) : exp (s • Q) * exp ((-s) • Q) = 1 := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  rw [neg_smul, ← exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel, exp_zero]

lemma exp_tilt_distance (hm : Commute M Q) (hd : ‖M-Q‖ ≤ d) (s : ℝ) :
    ‖exp (s • M) * exp ((-s) • Q)‖ ≤ Real.exp (|s| * d) := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  rw [← exp_add_of_commute ((hm.smul_left s).smul_right (-s)),
    neg_smul, ← sub_eq_add_neg, ← smul_sub]
  exact (exp_tilt_norm _ s).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hd (abs_nonneg s)))

/-- The two changes of weight have cost at most exp(|s| d) each.
The measured charge M need not commute with the Hamiltonian. -/
theorem exp_tilted_propagator (hH : IsSelfAdjoint H₀) (hc : Commute H₀ Q)
    (hm : Commute M Q) (hd : ‖M-Q‖ ≤ d)
    (he : ‖exp (s • Q) * E * exp ((-s) • Q)‖ ≤ ε) (t : ℝ) :
    ‖exp (s • M) * propagator (H₀+E) t * exp ((-s) • M)‖ ≤
      Real.exp (2 * |s| * d + |t| * ε) := by
  have hr : exp ((-s) • Q) * exp (s • Q) = 1 := by
    simpa only [neg_neg] using exp_tilt_cancel Q (-s)
  apply tilted_propagator_change hH (hc.smul_right s).exp_right (exp_tilt_cancel Q s) hr he
  · rw [show 2 * |s| * d / 2 = |s| * d by ring]
    exact exp_tilt_distance hm hd s
  · rw [show 2 * |s| * d / 2 = |s| * d by ring]
    exact exp_tilt_distance hm.symm ((norm_sub_rev Q M).trans_le hd) s

/-- The part of the charge commuting with the perturbation cancels
exactly, so its norm does not affect the estimate. -/
theorem local_tilted_error (hQ : Q = Qloc + Qfar) (hc : Commute Qloc Qfar)
    (hf : Commute Qfar E) (hb : ‖Qloc‖ ≤ L) (s : ℝ) :
    ‖exp (s • Q) * E * exp ((-s) • Q)‖ ≤ Real.exp (2 * |s| * L) * ‖E‖ := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have hh : exp (s • Q) * E * exp ((-s) • Q) =
      exp (s • Qloc) * E * exp ((-s) • Qloc) := by
    have hx : exp (s • Qfar) * E * exp ((-s) • Qfar) = E := by
      rw [(hf.smul_left s).exp_left.eq, mul_assoc, exp_tilt_cancel, mul_one]
    rw [hQ, smul_add, smul_add, exp_add_of_commute ((hc.smul_left s).smul_right s),
      add_comm ((-s) • Qloc), exp_add_of_commute ((hc.symm.smul_left (-s)).smul_right (-s))]
    rw [show exp (s • Qloc) * exp (s • Qfar) * E *
          (exp ((-s) • Qfar) * exp ((-s) • Qloc)) =
        exp (s • Qloc) * (exp (s • Qfar) * E * exp ((-s) • Qfar)) * exp ((-s) • Qloc)
        by simp only [mul_assoc], hx]
  have hu (r : ℝ) : ‖exp (r • Qloc)‖ ≤ Real.exp (|r| * L) :=
    (exp_tilt_norm _ _).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hb (abs_nonneg r)))
  have hl := (norm_mul_le _ E).trans
    (mul_le_mul_of_nonneg_right (hu s) (norm_nonneg _))
  rw [hh]
  apply (norm_mul_le _ _).trans
  refine (mul_le_mul hl (hu (-s)) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [abs_neg, show 2 * |s| * L = |s| * L + |s| * L by ring, Real.exp_add]
  ring

end Mbl.Transport
