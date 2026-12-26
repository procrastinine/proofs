import Kpz.ThermalPressure.KernelPoly
import Kpz.ThermalPressure.JointMomentum

/-!
# Symbols of polynomials in the rows

On the spectral coordinates of the charge, every row acts by multiplication
by its phase, every adjoint row by the conjugate phase and every
translation by a power of the momentum phase. A polynomial in these
operators therefore acts by multiplication by the same polynomial in the
phases, its symbol.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy MeasureTheory
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology ContDiff
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

section Symbols
open Kpz.Profile Kpz.Profile.Scatter.Cell Kpz.Profile.Scatter
open Kpz.ThermalDefect.Slots Kpz.ThermalDefect.Slots.Rectangular
open Kpz.Profile.Scatter.RectangleModule Joint

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)}
  {F : PhysicalFamily (square D hS (rank_bound site)) site}
  {m : ℕ} [NeZero m] {c : Flows} {hc : Periodic.width c + 1 ≤ m}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1} {v : Fin n → ℝ}
  {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (g.form.H →L[ℂ] g.form.H)}

namespace Rows
variable (X : FamilyRows hS D F hc g v) (hv : v ≠ 0)
  (A : Model g.equilibrium (X.family hv).operators ρ) (Dt : Transform ρ (cellCharge hS D hc g v))

/-- The operator `P` acts on the spectral coordinates by multiplication by `σ`. -/
def Symbol (P : g.form.H →L[ℂ] g.form.H) (σ : Ω → ℂ) : Prop :=
  ∀ y : g.form.H, coeff Dt (P y) =ᵐ[cyclicLaw ρ (cellCharge hS D hc g v)] fun w => σ w * coeff Dt y w

variable {X hv A Dt}

lemma Symbol.one : Symbol Dt (1 : g.form.H →L[ℂ] g.form.H) (fun _ => 1) :=
  fun y => Eventually.of_forall fun w => by simp

lemma Symbol.add {P Q : g.form.H →L[ℂ] g.form.H} {σ τ : Ω → ℂ} (hP : Symbol Dt P σ)
    (hQ : Symbol Dt Q τ) : Symbol Dt (P + Q) (σ + τ) := fun y => by
  filter_upwards [hP y,hQ y,Lp.coeFn_add (coeff Dt (P y)) (coeff Dt (Q y))] with w h₁ h₂ h₃
  rw [ContinuousLinearMap.add_apply,map_add,h₃,Pi.add_apply,h₁,h₂,Pi.add_apply]
  ring

lemma Symbol.smul {P : g.form.H →L[ℂ] g.form.H} {σ : Ω → ℂ} (hP : Symbol Dt P σ) (z : ℂ) :
    Symbol Dt (z • P) (z • σ) := fun y => by
  filter_upwards [hP y,Lp.coeFn_smul z (coeff Dt (P y))] with w h₁ h₂
  rw [ContinuousLinearMap.smul_apply,map_smul,h₂,Pi.smul_apply,h₁,Pi.smul_apply,smul_eq_mul,
    smul_eq_mul]
  ring

lemma Symbol.mul {P Q : g.form.H →L[ℂ] g.form.H} {σ τ : Ω → ℂ} (hP : Symbol Dt P σ)
    (hQ : Symbol Dt Q τ) : Symbol Dt (P * Q) (σ * τ) := fun y => by
  filter_upwards [hP (Q y),hQ y] with w h₁ h₂
  change coeff Dt (P (Q y)) w = _
  rw [h₁,h₂,Pi.mul_apply]
  ring

lemma Symbol.sum {ι : Type*} (s : Finset ι) {P : ι → g.form.H →L[ℂ] g.form.H} {σ : ι → Ω → ℂ}
    (h : ∀ j ∈ s, Symbol Dt (P j) (σ j)) : Symbol Dt (∑ j ∈ s, P j) (∑ j ∈ s, σ j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro y
    filter_upwards [Lp.coeFn_zero ℂ 2 (cyclicLaw ρ (cellCharge hS D hc g v))] with w hw
    rw [Finset.sum_empty,Finset.sum_empty,ContinuousLinearMap.zero_apply,map_zero,hw]
    simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

lemma Symbol.row (i : RowIndex d) (u : ℝ) :
    Symbol Dt (X.cut i u).T (fun w => (RowFamily.extend A Dt i).F w u) := fun y =>
  (RowFamily.extend A Dt i).coeff_apply y u

lemma Symbol.adjoint_row (i : RowIndex d) (u : ℝ) :
    Symbol Dt ((X.cut i u).T).adjoint (fun w => conj ((RowFamily.extend A Dt i).F w u)) := fun y =>
  (RowFamily.extend A Dt i).coeff_adjoint y u

lemma Symbol.translate (m : ℤ) :
    Symbol Dt (spatial g.equilibrium m) (fun w => A.space m w) := fun y => by
  rw [← A.shift]
  exact coeff_mul Dt y (A.space m)

end Rows

end Symbols

end Kpz.ThermalPressure.Kernel
