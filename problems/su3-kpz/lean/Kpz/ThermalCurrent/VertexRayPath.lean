import Kpz.ThermalCurrent.VertexRayOuter
import Kpz.ThermalCurrent.VertexRaySource
import Kpz.ThermalCurrent.VertexRayResolution
import Kpz.ThermalCurrent.VertexPowerJoint
import Kpz.Yangian.HighestDominance

/-!
# Finite root data for the exceptional squares

Record inner products of positive roots after clearing a common
denominator. The potential joint highest weights differ from the
highest short root by a signed short root or zero. In this parametrization
the one-direction test, the energy formula and both edge obstructions
can be checked by integer arithmetic.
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

/-- A signed root or zero, encoded by its coefficient and root index. -/
abbrev Label (r : ℕ) := ℤ × Fin r

structure Data (r m : ℕ) where
  scale : ℕ
  gram : Fin r → Fin r → ℤ
  highest : Fin r
  omitted : Fin r
  label : Fin m → Label r
  top : Fin m
  cost : ℕ → ℤ

namespace Data

variable (D : Data r m')

def inner (a b : Label r) : ℤ := a.1 * b.1 * D.gram a.2 b.2

def site : Label r := (1,D.highest)

def signed (i : Fin r) (s : Bool) : Label r := (if s then 1 else -1,i)

def lengthSq (a b : Label r) : ℤ := D.inner a a + D.inner b b - 2*D.inner a b

def differenceSq (a b c : Label r) : ℤ :=
  D.inner a a + D.inner b b + D.inner c c -
    2*D.inner a b - 2*D.inner a c + 2*D.inner b c

def split (k i j : Fin r) : Prop :=
  D.differenceSq (1,k) (1,i) (1,j) = 0

def score (a : Label r) : ℤ :=
  D.inner D.site D.site + D.inner a a + 2*D.inner D.site a +
    ∑ i, (D.inner (1,i) D.site + D.inner (1,i) a)

def obstruction (s t : Fin m') (b a k : Fin r) : Prop :=
  D.differenceSq (D.label s) (D.label t) (1,b) = 0 ∧
  ((D.split b a k ∧ D.inner (1,a) D.site + D.inner (1,a) (D.label s) = 0) ∨
   (D.split k a b ∧ D.inner (1,a) D.site + D.inner (1,a) (D.label t) = 0))

/-- All conditions concern a finite integer table. The last condition
requires witnesses for the possible nonconsecutive pairs only. -/
structure Path : Prop where
  pos : 0 < D.scale
  least : ∀ i, D.gram D.highest D.highest ≤ D.gram i i
  generates : ∀ i, D.gram D.highest i = 0 ∨ i = D.omitted ∨
    D.gram D.highest D.highest < D.gram i i ∨ ∃ j k, D.split i j k
  zero : ∃ t, D.label t = (0,D.highest)
  dominant : ∀ i s, D.gram i i = D.gram D.highest D.highest →
    (∃ t, D.label t = signed i s) ∨
      ∃ j, D.inner (1,j) D.site + D.inner (1,j) (signed i s) < 0
  unique : ∀ t, D.inner D.site (D.label t) = D.inner D.site D.site → t = D.top
  casimir : ∀ t, D.score (D.label t) = D.cost t.val
  gaps : ∀ t : Fin m', t.val+1 < m' → D.cost (t.val+1) ≠ D.cost t.val
  step : ∀ s t : Fin m', s.val+1 < t.val →
    2*(D.scale:ℤ) < D.lengthSq (D.label s) (D.label t) ∨
    (∃ b a k, D.obstruction s t b a k) ∨ (∃ b a k, D.obstruction t s b a k)

/-- A realization only specifies the Gram matrix, so orthogonal
changes of Cartan coordinates have no effect. -/
def Realized (U : RootBasis V L J) (e : Fin r ≃ J) : Prop :=
  ∀ i j, (D.scale:ℝ) * (U.rootWeight (e i) ⬝ᵥ U.rootWeight (e j)) = D.gram i j

end Data

end ShortRoot
end Kpz.ThermalCurrent
