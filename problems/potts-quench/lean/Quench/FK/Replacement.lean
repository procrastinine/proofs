module

public import Quench.FK.Quench
public import Quench.FK.Products

/-!
# A change of couplings anywhere on the time circle

Keep arbitrary finite products of imaginary-time kernels on both
sides of a chosen interval. Replacing the Hamiltonian on any part
of the interval by a stronger one increases every oriented
measurement at the chosen observation time. The derivative is a
connected trace with the same orientation.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK.Network

open Matrix Set
open scoped Matrix.Norms.Operator

variable {E J C : Type*} [Fintype E] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

variable (A B : Network J E) (L R F : Matrix (J → C) (J → C) ℝ)

/-- A normalized measurement with a varying interface on the opposite
side of the imaginary-time circle. -/
def profile (β s : ℝ) :=
  mixed A B β (R * F * L) s / mixed A B β (R * (1 : Matrix (J → C) (J → C) ℝ) * L) s

def expectation (D F : Matrix (J → C) (J → C) ℝ) := trace (D * F) / trace D

theorem profile_zero (β : ℝ) :
    profile A B L R F β 0 = expectation (L * B.heat C 0 β * R) F := by
  simp only [profile, mixed, heat_zero, sub_zero, Matrix.one_mul, Matrix.mul_one, expectation]
  rw [Matrix.mul_assoc (R * F), Matrix.mul_assoc R L, trace_mul_comm (R * F),
    trace_mul_comm R, Matrix.mul_assoc _ R F]

theorem profile_full (β : ℝ) :
    profile A B L R F β β = expectation (L * A.heat C 0 β * R) F := by
  simp only [profile, mixed, sub_self, heat_zero, Matrix.mul_one, expectation]
  rw [← Matrix.mul_assoc (A.heat C 0 β), ← Matrix.mul_assoc (A.heat C 0 β) R L,
    trace_mul_comm _ L, trace_mul_comm _ L]
  simp only [Matrix.mul_assoc]

variable [Nonempty C]
variable {A B L R F}

theorem profile_deriv {β s : ℝ} (hs : s ∈ Icc 0 β) (hl : Evolution E L)
    (hr : Evolution E R) (F : Matrix (J → C) (J → C) ℝ) :
    HasDerivAt (profile A B L R F β)
      (covariance (A.heat C 0 s * R) (L * B.heat C 0 (β-s)) F (B.H C - A.H C)) s := by
  have h₁ := (Evolution.single A 0 hs.1).mul hr
  have h₂ := hl.mul (Evolution.single B 0 (sub_nonneg.mpr hs.2))
  have hp : mixed A B β (R * (1 : Matrix (J → C) (J → C) ℝ) * L) s ≠ 0 := by
    simpa only [mixed, Matrix.mul_one, Matrix.mul_assoc] using (h₁.mul h₂).trace_positive.ne'
  have hd := (mixed_deriv A B β (R * F * L) s).fun_div
    (mixed_deriv A B β (R * (1 : Matrix (J → C) (J → C) ℝ) * L) s) hp
  unfold profile
  simpa only [covariance, fluctuation, bracket, Matrix.mul_one, Matrix.mul_assoc, mixed] using hd

theorem profile_monotone {β : ℝ} (hl : Evolution E L) (hr : Evolution E R)
    (h : Oriented (B.H C - A.H C)) (hf : Oriented F) :
    MonotoneOn (profile A B L R F β) (Icc 0 β) := by
  have hd (s : ℝ) (hs : s ∈ Icc 0 β) := profile_deriv (A := A) (B := B) hs hl hr F
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
  · exact fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
  intro s hs
  have hi : s ∈ Icc 0 β := interior_subset hs
  rw [(hd s hi).deriv]
  have h₁ := (Evolution.single A 0 hi.1).mul hr
  have h₂ := hl.mul (Evolution.single B 0 (sub_nonneg.mpr hi.2))
  exact (h₁.associated h₂).positive hf h

theorem replace {β : ℝ} (hβ : 0 ≤ β) (hl : Evolution E L) (hr : Evolution E R)
    (h : Oriented (B.H C - A.H C)) (hf : Oriented F) :
    expectation (L * B.heat C 0 β * R) F ≤ expectation (L * A.heat C 0 β * R) F := by
  have he := profile_monotone (β := β) hl hr h hf
    (left_mem_Icc.mpr hβ) (right_mem_Icc.mpr hβ) hβ
  rw [profile_zero, profile_full] at he
  exact he

end Quench.FK.Network
