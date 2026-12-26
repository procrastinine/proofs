import Kpz.ThermalPressure.KernelCentre
import Kpz.ThermalPressure.KernelVitali

/-!
# Holomorphic dependence of a cut expectation on its gate
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalPressure.Kernel

variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α]
  (η : Bond d) (β : ℝ) {R S Y : ℂ → Term α d} {s : Set ℂ}

omit [NeZero d] in
lemma vertex_differentiable (i : Fin n) (h : DifferentiableOn ℂ R s) :
    DifferentiableOn ℂ (fun z => thA i (R z)) s :=
  (thA (α:=α) (d:=d) i).toLinearMap.toContinuousLinearMap.differentiable.comp_differentiableOn h

lemma energy_differentiable (hr : DifferentiableOn ℂ R s) (hs : DifferentiableOn ℂ S s)
    (hy : DifferentiableOn ℂ Y s) (n : ℕ) :
    DifferentiableOn ℂ (fun z => energy η (R z) (S z) (Y z) n) s :=
  (differentiableOn_const _).add ((vertex_differentiable _ hy).add
    ((((vertex_differentiable _ hr).mul (differentiableOn_const _)).mul
      (vertex_differentiable _ hs)).sub (differentiableOn_const _)))

lemma raw_differentiable {E A : ℂ → Joint α d (edges n+1)}
    (he : DifferentiableOn ℂ E s) (ha : DifferentiableOn ℂ A s) :
    DifferentiableOn ℂ (fun z => raw η β (E z) (A z)) s := by
  have hw : DifferentiableOn ℂ (fun z => ThermalState.weight (E z) β) s := by
    unfold ThermalState.weight
    exact (show Differentiable ℂ (NormedSpace.exp (𝔸 := Joint α d (edges n+1))) from
      fun z => (NormedSpace.exp_analytic z).differentiableAt).comp_differentiableOn
        (he.neg.const_smul β)
  simp only [raw,div_eq_mul_inv]
  exact ((Matrix.traceLinearMap _ ℂ ℂ).toContinuousLinearMap.differentiable.comp_differentiableOn
    (hw.mul ha)).mul (differentiableOn_const _)

end Kpz.ThermalPressure.Kernel
