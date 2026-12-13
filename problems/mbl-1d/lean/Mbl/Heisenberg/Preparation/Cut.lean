module

public import Mbl.Heisenberg.Rotation.Preparation
public import Mbl.Heisenberg.Rotation.Field
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Splitting the interaction at one clean cut
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Rotation

/-- The total number operator on an arbitrary finite set. -/
abbrev totalUp (Λ : Finset ℤ) := ∑ i ∈ Λ, number Λ i

/-- A holomorphic extension along one line through ω, only required
to agree on those real points where the formula is in use. -/
def Along {Λ : Finset ℤ} (X : Sample → Op Λ) (G : Set Sample)
    (ω v : Sample) (r L : ℝ) : Prop :=
  ∃ Y : ℂ → Op Λ, DifferentiableOn ℂ Y (Metric.ball 0 r) ∧
    (∀ z ∈ Metric.ball (0:ℂ) r, ‖Y z‖ ≤ L) ∧
    ∀ t : ℝ, |t| < r → ω + t • v ∈ G → Y t = X (ω + t • v)

/-- Three consecutive intervals of m sites form one candidate cut.
The two outer sites of its strip are included only for the bonds that
enter the cut from outside. -/
structure Cut where
  a : ℤ
  m : ℕ

namespace Cut

variable (c : Cut)

def sites := Ioc c.a (c.a+3*c.m)
def mid := Ioc (c.a+c.m) (c.a+2*c.m)
def strip := Icc c.a (c.a+3*c.m+1)
def west := Icc c.a (c.a+2*c.m)
def east := Icc (c.a+c.m+1) (c.a+3*c.m+1)

lemma sites_sub : c.sites ⊆ c.strip := by
  intro x hx
  simp only [sites,strip,mem_Ioc,mem_Icc] at hx ⊢
  omega

lemma west_sub : c.west ⊆ c.strip := by
  intro x hx
  simp only [west,strip,mem_Icc] at hx ⊢
  omega

lemma east_sub : c.east ⊆ c.strip := by
  intro x hx
  simp only [east,strip,mem_Icc] at hx ⊢
  omega

/-- The baseline gap is measured with the Hamiltonian in units of W.
The larger field cube gives room to shift a physical sample slightly. -/
def domain (u : ℝ) : Set Sample :=
  {ω | (∀ i ∈ c.sites, |ω i| ≤ 2) ∧ Clean c.sites 1 (u^64)⁻¹ ω}

/-- The diagonal field on the cut, embedded by identity at both ends. -/
def longitudinal (ω : Sample) :=
  embed c.sites_sub (realDiag (energy c.sites 1 ω))

structure Terms (u : ℝ) (Λ : Finset ℤ) (L : ℝ) where
  op : Sample → Op Λ
  measurable : Measurable[localSpace field c.sites] op
  zero : ∀ ω ∉ c.domain u, op ω = 0
  adjoint : ∀ ω, IsSelfAdjoint (op ω)
  conserve : ∀ ω, Commute (op ω) (totalUp Λ)
  along : ∀ ω ∈ c.domain u, ∀ v : Sample, (∀ i ∈ c.sites, |v i| ≤ 1) →
    Along op (c.domain u) ω v (u^128)⁻¹ L

/-- The middle spins are classical controls for the two retained terms.
The only term which can still change these spins is the remainder. -/
structure Reduction (u : ℝ) where
  L : c.Terms u c.west (u^1000)⁻¹
  R : c.Terms u c.east (u^1000)⁻¹
  F : c.Terms u c.strip (u^(1000*c.m))⁻¹
  L_congr : ∀ ω ∈ c.domain u, ∀ ω' ∈ c.domain u,
    (∀ i ∈ c.west, ω i = ω' i) → L.op ω = L.op ω'
  R_congr : ∀ ω ∈ c.domain u, ∀ ω' ∈ c.domain u,
    (∀ i ∈ c.east, ω i = ω' i) → R.op ω = R.op ω'
  L_control : ∀ ω, ∀ i ∈ c.mid, Commute (L.op ω) (Z c.west i)
  R_control : ∀ ω, ∀ i ∈ c.mid, Commute (R.op ω) (Z c.east i)
  exact : ∀ ω ∈ c.domain u,
    ∃ U : Op c.sites, U ∈ unitary (Op c.sites) ∧ Commute U (totalUp c.sites) ∧
      coords (embed c.sites_sub U)
        (c.longitudinal ω + ((u^4096)⁻¹ : ℝ) • bonds c.strip) =
      c.longitudinal ω + embed c.west_sub (L.op ω) + embed c.east_sub (R.op ω) + F.op ω

end Cut

/-- Uniform local reduction at one clean cut. -/
def CleanReduction : Prop :=
  ∀ (u : ℝ) (c : Cut), 2^20 ≤ u → 1 ≤ c.m → (2:ℝ)^(3*c.m+2) ≤ u →
    Nonempty (c.Reduction u)

end Rotation

end Mbl.Heisenberg
