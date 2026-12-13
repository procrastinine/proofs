module

public import Quench.FK.NetworkOrder

/-!
# An ordered imaginary-time quench

Two ferromagnetic Potts Hamiltonians occupy complementary intervals
of a time circle. We vary the length of the first interval, measuring
a fixed observable at the change of couplings. Differentiating the
normalized trace inserts the difference of the Hamiltonians at the
other end of the interval. For stronger exchange and weaker fields,
the result is nonnegative on all positively oriented measurements.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Matrix Filter Topology NormedSpace Set
open scoped Matrix.Norms.Operator

section

variable {X : Type*} [Fintype X]

private theorem trace_deriv {t : ℝ} {f : ℝ → Matrix X X ℝ} {D : Matrix X X ℝ}
    (h : HasDerivAt f D t) : HasDerivAt (fun s => trace (f s)) (trace D) t :=
  (Matrix.traceLinearMap X ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

private theorem trace_difference (A B L R F : Matrix X X ℝ) :
    trace (((-A * L) * F) * R + (L * F) * (R * B)) = bracket L R F (B-A) := by
  rw [trace_add, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul, trace_neg,
    Matrix.mul_assoc A L, Matrix.mul_assoc A (L*F), trace_mul_comm A,
    ← Matrix.mul_assoc (L*F), bracket, Matrix.mul_sub, trace_sub, sub_eq_neg_add]

end

namespace Network

variable {J E C : Type*} [Fintype J] [DecidableEq J] [Fintype E] [Fintype C] [DecidableEq C]
  [Nonempty C] (A B : Network J E)

/-- Numerator of the measurement where the Hamiltonian changes. -/
def mixed (β : ℝ) (F : Matrix (J → C) (J → C) ℝ) (s : ℝ) :=
  trace (A.heat C 0 s * F * B.heat C 0 (β-s))

/-- A trace with two distinct imaginary-time evolutions. -/
def quench (β : ℝ) (F : Matrix (J → C) (J → C) ℝ) (s : ℝ) :=
  mixed A B β F s / trace (A.heat C 0 s * B.heat C 0 (β-s))

def gibbs (β : ℝ) (F : Matrix (J → C) (J → C) ℝ) :=
  trace (A.heat C 0 β * F) / trace (A.heat C 0 β)

omit [Nonempty C] in
theorem quench_zero (β : ℝ) (F : Matrix (J → C) (J → C) ℝ) :
    quench A B β F 0 = B.gibbs β F := by
  rw [quench, mixed, heat_zero, Matrix.one_mul, Matrix.one_mul, sub_zero, trace_mul_comm F, gibbs]

omit [Nonempty C] in
theorem quench_full (β : ℝ) (F : Matrix (J → C) (J → C) ℝ) :
    quench A B β F β = A.gibbs β F := by
  rw [quench, mixed, sub_self, heat_zero, Matrix.mul_one, Matrix.mul_one, gibbs]

omit [Nonempty C] in
theorem mixed_deriv (β : ℝ) (F : Matrix (J → C) (J → C) ℝ) (s : ℝ) :
    HasDerivAt (mixed A B β F)
      (bracket (A.heat C 0 s) (B.heat C 0 (β-s)) F (B.H C - A.H C)) s := by
  have ha : HasDerivAt (A.heat C 0) (-A.H C * A.heat C 0 s) s := by
    unfold heat
    simpa only [zero_smul, zero_sub] using! hasDerivAt_exp_smul_const' (-A.H C) s
  have hb : HasDerivAt (fun u => B.heat C 0 (β-u)) (B.heat C 0 (β-s) * B.H C) s := by
    have h := (hasDerivAt_exp_smul_const (-B.H C) (β-s)).scomp s
      ((hasDerivAt_id' s).const_sub β)
    simpa only [heat, zero_smul, zero_sub, Function.comp_def, neg_one_smul, Matrix.mul_neg,
      neg_neg] using! h
  rw [← trace_difference]
  exact trace_deriv ((ha.mul_const F).fun_mul hb)

theorem quench_deriv {β s : ℝ} (hs : s ∈ Icc 0 β) (F : Matrix (J → C) (J → C) ℝ) :
    HasDerivAt (quench A B β F)
      (covariance (A.heat C 0 s) (B.heat C 0 (β-s)) F (B.H C - A.H C)) s := by
  have h := mixed_deriv A B β (1 : Matrix (J → C) (J → C) ℝ) s
  unfold mixed at h
  simp only [Matrix.mul_one] at h
  have hp := mixed_trace_pos A B (C := C) hs.1 (sub_nonneg.mpr hs.2) 0 0
  have hd := (mixed_deriv A B β F s).fun_div h hp.ne'
  unfold quench mixed
  unfold mixed at hd
  simpa only [covariance, fluctuation, bracket, Matrix.mul_one] using! hd

variable {A B}

theorem quench_monotone {β : ℝ} {F : Matrix (J → C) (J → C) ℝ}
    (h : Oriented (B.H C - A.H C)) (hF : Oriented F) :
    MonotoneOn (quench A B β F) (Icc 0 β) := by
  have hd (s : ℝ) (hs : s ∈ Icc 0 β) := quench_deriv A B hs F
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
  · exact fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
  intro s hs
  have hi : s ∈ Icc 0 β := interior_subset hs
  rw [(hd s hi).deriv]
  exact (associated A B hi.1 (sub_nonneg.mpr hi.2) 0 0).positive hF h

theorem gibbs_comparison {β : ℝ} (hβ : 0 ≤ β) {F : Matrix (J → C) (J → C) ℝ}
    (h : Oriented (B.H C - A.H C)) (hF : Oriented F) :
    B.gibbs β F ≤ A.gibbs β F := by
  have he := quench_monotone (β := β) h hF (left_mem_Icc.mpr hβ) (right_mem_Icc.mpr hβ) hβ
  rw [quench_zero, quench_full] at he
  exact he

theorem Stronger.gibbs {β : ℝ} (hβ : 0 ≤ β) {F : Matrix (J → C) (J → C) ℝ}
    (h : Stronger A B) (hF : Oriented F) : B.gibbs β F ≤ A.gibbs β F :=
  gibbs_comparison hβ h.oriented hF

end Network

end Quench.FK
