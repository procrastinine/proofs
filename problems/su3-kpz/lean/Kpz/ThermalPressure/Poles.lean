import Kpz.ThermalPressure.Time

/-!
# Uniform expansion for all poles in a finite range of shifts
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell Kpz.ThermalState.Fusion

variable {k : ℕ}

def inversePole (u : ℤ) (n : ℕ) (z : ℂ) := (poleProduct ((n:ℤ)+1+u) z)⁻¹

lemma inversePole_order (u : ℤ) : SameOrder 2 (inversePole u) (pair 0) := by
  have hx := pair_order (tip*u)
  have hp : Large fun n z => pair (tip*u) n z = inversePole u n z :=
    (pole_shift u).mono fun n z h => h.2.symm
  exact ⟨hx.left.congr hp,hx.right,hx.remainder.congr (hp.mono fun _ _ h =>
    congrArg (· - _) h)⟩

lemma quadratic_eq (a : Jet.Plane k) (n : ℕ) (w : ℂ) :
    (quadratic (a,n) w)⁻¹ = inversePole (height a) n w := by
  rw [inversePole,poleProduct_eq,quadratic,width]
  push_cast
  rfl

def atomLoss (a : Jet.Plane k) (u : ℤ) (j n : ℕ) (w : ℂ) :=
  iteratedDeriv j (inversePole u n) w -
    if j = 0 then (quadratic (a,n) w)⁻¹ else 0

lemma atomLoss_order (a : Jet.Plane k) (u : ℤ) (j : ℕ) :
    Fraction (max 3 (2+j)) (atomLoss a u j) := by
  cases j with
  | zero =>
    refine ((inversePole_order u).remainder.sub (inversePole_order (height a)).remainder).congr ?_
    apply Large.of_forall
    intro n z
    simp only [atomLoss,iteratedDeriv_zero,quadratic_eq,ite_true,Pi.sub_apply]
    ring
  | succ j =>
    rw [max_eq_right (by omega : 3 ≤ 2+j.succ)]
    exact ((inversePole_order u).left.derivatives _).congr
      (Large.of_forall fun _ _ => by simp [atomLoss])

lemma atomLoss_bound (a : Jet.Plane k) (u : ℤ) (j : ℕ) :
    ∃ C L : ℝ, 0 ≤ C ∧ ∀ n w, cone n w → L ≤ extent n w →
      ‖atomLoss a u j n w‖ * extent n w ^ 3 ≤ C := by
  obtain ⟨C,L,hc,he⟩ := (atomLoss_order a u j).uniform
  refine ⟨C,max L 4,hc,fun n w hw hL => ?_⟩
  obtain ⟨hs,h₄⟩ := max_le_iff.mp hL
  refine le_trans ?_ (he n w hw hs)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ extent n w)
    (le_max_left _ _)) (norm_nonneg _)

theorem uniform_atomLoss (k m D : ℕ) :
    ∃ C L : ℝ, 0 ≤ C ∧ ∀ (i : RowIndex k) (u : ℤ), |u| ≤ D → ∀ j : Fin m,
      ∀ w, cone i.2 w → L ≤ scale i w →
        ‖atomLoss i.1 u j.val i.2 w‖ * scale i w ^ 3 ≤ C := by
  let S := Jet.Plane k × Set.Icc (-(D:ℤ)) (D:ℤ) × Fin m
  choose C L hc he using fun x : S => atomLoss_bound x.1 x.2.1.val x.2.2.val
  obtain ⟨E,hE⟩ := (Set.finite_range C).bddAbove
  obtain ⟨R,hR⟩ := (Set.finite_range L).bddAbove
  refine ⟨max E 0,R,le_max_right _ _,fun i u hu j w hw hs => ?_⟩
  let x : S := (i.1,⟨u,abs_le.mp hu⟩,j)
  exact (he x i.2 w hw ((hR (Set.mem_range_self x)).trans hs)).trans
    ((hE (Set.mem_range_self x)).trans (le_max_left _ _))

end Kpz.ThermalPressure
