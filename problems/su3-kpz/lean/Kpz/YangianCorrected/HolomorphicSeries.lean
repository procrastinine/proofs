import Kpz.YangianCorrected.PhysicalSeries
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic

/-!
# Dependence of the fundamental coefficients on local corrections

We work entrywise on the doublet, so no norm on matrices of physical
observables needs to be chosen. Every finite recursion step preserves
holomorphic dependence on a complex parameter.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Fundamental
open Axis Matrix Finset
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

def Holomorphic (X : ℂ → Block A) := ∀ i k, Differentiable ℂ (fun z => X z i k)

namespace Holomorphic
variable {X Y : ℂ → Block A}

theorem const (U : Block A) : Holomorphic (fun _ => U) :=
  fun _ _ => differentiable_const _

theorem add (hx : Holomorphic X) (hy : Holomorphic Y) : Holomorphic (fun z => X z + Y z) :=
  fun i k => (hx i k).add (hy i k)

theorem sub (hx : Holomorphic X) (hy : Holomorphic Y) : Holomorphic (fun z => X z - Y z) :=
  fun i k => (hx i k).sub (hy i k)

theorem mul (hx : Holomorphic X) (hy : Holomorphic Y) : Holomorphic (fun z => X z * Y z) := by
  intro i k
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  exact ((hx i 0).mul (hy 0 k)).add ((hx i 1).mul (hy 1 k))

theorem smul (hx : Holomorphic X) (c : ℂ) : Holomorphic (fun z => c • X z) :=
  fun i k => (hx i k).const_smul c

theorem sum {ι : Type*} {F : ℂ → ι → Block A} {s : Finset ι}
    (h : ∀ i ∈ s, Holomorphic (fun z => F z i)) :
    Holomorphic (fun z => ∑ i ∈ s, F z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem scalar_block {x : ℂ → A} (hx : Differentiable ℂ x) :
    Holomorphic (fun z => scalar (x z)) := by
  intro i k
  fin_cases i <;> fin_cases k <;> simp [scalar,hx]

theorem adj (hx : Holomorphic X) : Holomorphic (fun z => sharp (X z)) :=
  (scalar_block ((hx 0 0).add (hx 1 1))).sub hx

theorem translated {M : ℂ → ℕ → Block A} (hm : ∀ i, Holomorphic (fun z => M z i))
    (c : ℂ) (k : ℕ) : Holomorphic (fun z => shift c (M z) k) := by
  cases k with
  | zero => exact hm _
  | succ n =>
    simp only [shift]
    exact sum (fun i _ => (hm (i+1)).smul _)

theorem det {M : ℂ → ℕ → Block A} (hm : ∀ i, Holomorphic (fun z => M z i))
    (n : ℕ) : Holomorphic (fun z => determinant (M z) n) := by
  simp only [determinant,convolution,dual]
  exact sum (fun i _ => (hm i).mul (translated hm _ _).adj)

variable {q : Triple A} {j : ℂ → Triple A}

theorem residual_block (hj : ∀ a, Differentiable ℂ (fun z => j z a))
    (hx : Holomorphic X) (hy : Holomorphic Y) (a : Axis) :
    Holomorphic (fun z => error q (j z) (X z) (Y z) a) := by
  have hu : Holomorphic (fun z => lift (j z) a) := scalar_block (hj _)
  exact (((const _).mul hx).sub (hx.mul (const _))).add
    (((hu.add (const _)).mul hy).sub (hy.mul (hu.sub (const _))))

theorem fix_trace {R : ℂ → Triple (Block A)}
    (h : ∀ a, Holomorphic (fun z => R z a)) :
    Holomorphic (fun z => correction (R z)) := by
  intro i k
  have hv := ((h e 0 1).sub (h Axis.h 0 0)).const_smul (2:ℂ)⁻¹
  fin_cases i <;> fin_cases k <;> simp only [correction,charge] <;>
    first | exact hv | exact h f 0 0 | exact (h e 0 0).neg | exact hv.neg

theorem partial_series (q : Triple A) (hj : ∀ a, Differentiable ℂ (fun z => j z a))
    (n i : ℕ) : Holomorphic (fun z => partialSeries q (j z) n i) := by
  induction n generalizing i with
  | zero => exact const _
  | succ n ih =>
    by_cases hi : i = n+1
    · subst i
      simp only [partialSeries,Function.update_self,step]
      exact (fix_trace (residual_block hj (const _) (ih n))).sub ((det ih _).smul _)
    · simp only [partialSeries,Function.update_of_ne hi]
      exact ih i

theorem coefficients (q : Triple A) (hj : ∀ a, Differentiable ℂ (fun z => j z a))
    (n : ℕ) : Holomorphic (fun z => series q (j z) n) := partial_series q hj n n

end Holomorphic
end Fundamental
end Kpz.Yangian.Corrected
