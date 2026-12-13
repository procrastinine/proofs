module

public import Mbl.Counting.Moment

/-!
# Insulating intervals and the distribution of transport

A nearby charge Q agrees with the measured charge M up to d. It commutes
with the Hamiltonian apart from an error E. Only the local piece of Q
meeting the error contributes to the cost of the exponential weight.
This gives two probability bounds for every normalized initial state.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting

open Finset Matrix NormedSpace Mbl.TraceBasis Mbl.Memory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {K I : Type*} [Fintype K] [DecidableEq K] [Fintype I]
    {P : I → Matrix K K ℂ} {σ U M : Matrix K K ℂ} {m : I → ℝ}

variable {s t d ε u L : ℝ}

/-- Deterministic conclusion of the interval construction. The charge
on the distant part of the interval has no size restriction. -/
def Cut {A : Type*} [CStarAlgebra A] (H M : A) (d ε : ℝ) : Prop :=
  ∃ H₀ E Q Qloc Qfar : A,
      H = H₀ + E ∧ IsSelfAdjoint H₀ ∧ Commute H₀ Q ∧ Commute M Q ∧ ‖M-Q‖ ≤ d ∧
      Q = Qloc + Qfar ∧ Commute Qloc Qfar ∧ Commute Qfar E ∧
      Real.exp ‖Qloc‖ * ‖E‖ ≤ ε

theorem Cut.tilt_bound {A : Type*} [CStarAlgebra A] {H M : A}
    (h : Cut H M d ε) (hs : |s| = 1/2) (t : ℝ) :
    ‖tilt M (propagator H (-t)) s‖ ≤ Real.exp (d + |t| * ε) := by
  obtain ⟨H₀, E, Q, Qloc, Qfar, rfl, hH, hc, hm, hd, hQ, hloc, hfar, he⟩ := h
  have h1 : 2 * |s| = 1 := by rw [hs]; norm_num
  have ht := Mbl.Transport.local_tilted_error hQ hloc hfar (le_refl ‖Qloc‖) s
  rw [h1, one_mul] at ht
  simpa only [tilt, h1, one_mul, abs_neg] using
    Mbl.Transport.exp_tilted_propagator hH hc hm hd (ht.trans he) (-t)

variable {H : Matrix K K ℂ}

theorem Cut.moment_bound (h : Cut H (charge P m) d ε) (hp : Projective P)
    (hσ : σ.PosSemidef) (ht : trace σ = 1) (hs : |s| = 1) (t : ℝ) :
    moment P m σ (propagator H (-t)) s ≤ Real.exp (2 * d + 2 * |t| * ε) := by
  have hi : |s / 2| = 1 / 2 := by rw [abs_div, hs, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hb := h.tilt_bound hi t
  have hc := moment_le hp hσ ht m (propagator H (-t)) (s / 2)
  rw [show 2 * (s / 2) = s by ring] at hc
  refine hc.trans ((pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq ?_)
  rw [sq, ← Real.exp_add]
  congr 1
  ring

/-- Two-sided probability that the charge changes by at least a. -/
def tail (P : I → Matrix K K ℂ) (m : I → ℝ) (σ U : Matrix K K ℂ) (a : ℝ) :=
  ∑ i, ∑ j, if a ≤ |m j - m i| then joint P σ U i j else 0

omit [DecidableEq K] in
lemma tail_le_moments (hσ : σ.PosSemidef) (P : I → Matrix K K ℂ)
    (m : I → ℝ) (U : Matrix K K ℂ) (a : ℝ) :
    Real.exp a * tail P m σ U a ≤ moment P m σ U 1 + moment P m σ U (-1) := by
  rw [tail, moment, moment, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have h0 : 0 ≤ joint P σ U i j := joint_nonneg hσ U _ _
  rw [← add_mul, one_mul, neg_one_mul]
  split_ifs with hx
  · apply mul_le_mul_of_nonneg_right _ h0
    refine (Real.exp_le_exp.mpr hx).trans ?_
    rcases le_total 0 (m j - m i) with he | he
    · rw [abs_of_nonneg he]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos he]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  · rw [mul_zero]
    exact mul_nonneg (by positivity) h0

/-- An exponentially decaying tail for every time and every state. -/
theorem Cut.tail_bound (h : Cut H (charge P m) d ε) (hp : Projective P)
    (hσ : σ.PosSemidef) (ht : trace σ = 1) (t a u : ℝ)
    (ha : 2 * d + 2 * |t| * ε ≤ a) :
    tail P m σ (propagator H (-t)) (a + u) ≤ 2 * Real.exp (-u) := by
  have h1 := h.moment_bound hp hσ ht (s := 1) (by norm_num) t
  have h2 := h.moment_bound hp hσ ht (s := -1) (by norm_num) t
  apply le_of_mul_le_mul_left _ (Real.exp_pos (a + u))
  refine (tail_le_moments hσ P m _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [← two_mul, mul_left_comm, ← Real.exp_add, add_neg_cancel_right]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ha) (by norm_num)

end Mbl.Counting

