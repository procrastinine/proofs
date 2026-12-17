import Kpz.ThermalDefect.FiniteJet

/-!
# The response as a linear map on a finite jet

The index zero carries the value at the entrance. The other entries
are ordinary derivatives, with no factorial in the denominator.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.Operator ContDiff Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

variable {d n : ℕ} [NeZero d] {ι κ μ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
  {X : Term ι d} {Y : Term κ d} {Z : Term μ d}

open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy
variable {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows}

variable {F : ℝ → Term ι d} {H : ℝ → Term κ d}


def registerMap (ι : Type) [Fintype ι] [DecidableEq ι]
    (Q : RationalSquare V) (m : ℕ) [NeZero m] (c : Flows) :
    (Fin m → Term ι d) →ₗ[ℂ] Term ι (d^m) where
  toFun X := response Q m (polynomial X) c
  map_add' X Y := by
    rw [polynomial_add]
    exact response_add Q m c (polynomial_smooth X) (polynomial_smooth Y)
  map_smul' z X := by
    rw [polynomial_smul]
    exact response_smul Q m c (polynomial_smooth X) z

omit [NeZero d] in
theorem registerMap_inputs (Q : RationalSquare V) (hf : Smooth F) (hc : width c ≤ m) :
    registerMap ι Q m c (inputs m F) = response Q m F c :=
  response_inputs Q hf hc

def registerBlock {A : Type} (a b : ι) : PairM ι A →ₗ[ℂ] Mat A where
  toFun X := fun i j => X (a,i) (b,j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def bareMap (Q : RationalSquare V) (m : ℕ) [NeZero m] (c : Flows) :
    (Fin m → One d) →ₗ[ℂ] One (d^m) where
  toFun X := registerBlock () () (registerMap Unit Q m c (fun i => siteHom _ _ (X i)))
  map_add' X Y := by simp only [Pi.add_apply, map_add, ← Pi.add_def]
  map_smul' z X := by simp only [Pi.smul_apply, map_smul, RingHom.id_apply, ← Pi.smul_def]

def firstMap (Q : RationalSquare V) (m : ℕ) [NeZero m] (c : Flows) :
    One d →ₗ[ℂ] One (d^m) :=
  (bareMap Q m c).comp (LinearMap.single ℂ (fun _ : Fin m => One d) 0)

end Kpz.ThermalDefect
