import Kpz.ThermalCurrent.VertexRayG2
import Kpz.ThermalCurrent.VertexRayF4

/-!
# The physical regular interactions for G₂ and F₄

The input is a normalized Gram matrix of the positive roots and a
highest column at the highest short root. The resulting regular
interaction is given by the successive Casimir gaps in path order,
with zero eigenvalue at the top. Its affine versions give the full
classification by the current test.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Kpz.ThermalVertex Kpz.ThermalRegister

variable {I I₀ L J : Type} [Fintype I] [Fintype I₀] [Fintype L] [Fintype J]
    {m s t : ℕ} {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ}
    {Γ : LongRoots I L} {Γ₀ : LongRoots I₀ L}
    {U : RootBasis V L J} {W : Rep G (Fin n)} {R : RootBasis W L J}

open Branching
open scoped ComplexOrder

namespace ShortRoot

variable {η ξ μ : L → ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ} {z w : Matrix Unit (Fin d) ℂ}


variable {E F : One d} {u : L → ℝ} {i j k p : J} {y : Matrix (Fin d) Unit ℂ}


variable {r m' : ℕ}

variable [NeZero d]

/-- Number the six positive roots by the short and long simple roots,
their sum, the highest short root, and the remaining long roots in
order of increasing height. -/
theorem g2_regular (H : RootFrame U ρ) (e : Fin 6 ≃ J)
    (h : G2Table.data.Realized U e) (hx : U.HighestColumn (U.rootWeight (e 3)) x) :
    ∃ (Q : RationalSquare V) (f : Fin Q.size ↪ Fin 4),
      f Q.root = 2 ∧ (Data.chart G2Table.path V f).Matches Q.S.pair ∧
      Q.z = (Data.chart G2Table.path V f).labels Q.root ∧
      Q.h8 = Q.S.bond (fun j => (Data.chart G2Table.path V f).energy j -
        (Data.chart G2Table.path V f).energy Q.root) :=
  h.regular G2Table.path H hx

/-- The positive roots are indexed in the order of `F4Table.coords`.
The highest short root is the first coordinate axis. -/
theorem f4_regular (H : RootFrame U ρ) (e : Fin 24 ≃ J)
    (h : F4Table.data.Realized U e) (hx : U.HighestColumn (U.rootWeight (e 0)) x) :
    ∃ (Q : RationalSquare V) (f : Fin Q.size ↪ Fin 5),
      f Q.root = 2 ∧ (Data.chart F4Table.path V f).Matches Q.S.pair ∧
      Q.z = (Data.chart F4Table.path V f).labels Q.root ∧
      Q.h8 = Q.S.bond (fun j => (Data.chart F4Table.path V f).energy j -
        (Data.chart F4Table.path V f).energy Q.root) :=
  h.regular F4Table.path H hx

end ShortRoot
end Kpz.ThermalCurrent
