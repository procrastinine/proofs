module

public import Squeezing.ChainOperators
public import Squeezing.Protection
public import Squeezing.GuardHilbert

@[expose] public section


/-! A precise target for the thermodynamic claim. This file defines a
proposition; it deliberately declares no theorem asserting the conjecture.
Volumes can form a subsequence, e.g. the even cubes of a fixed lattice. -/
noncomputable section
namespace Squeezing.Conjecture
open ChainOperators GuardHilbert Filter
open scoped Topology BigOperators

def basisTrace {N : ℕ} (A : Op N) : ℂ :=
  ∑ x : Exchange.Config N, (A (EuclideanSpace.single x (1:ℂ))) x

def gibbs {N : ℕ} (H A : Op N) (β : ℝ) : ℝ :=
  let W := NormedSpace.exp ((-β : ℂ) • H)
  (basisTrace (W*A) / basisTrace W).re

def jy (N : ℕ) : Op N := transverse N 1 0

def IsProduct {N : ℕ} (ψ : Space N) : Prop :=
  ∃ u : Fin N → Bool → ℂ, (∀ i, Complex.normSq (u i true) + Complex.normSq (u i false) = 1) ∧
    ∀ x : Exchange.Config N, ψ x = ∏ i, u i (x i)

structure Family where
  sites : ℕ → ℕ
  growing : Tendsto sites atTop atTop
  H : (k : ℕ) → Op (sites k)
  hermitian : ∀ k v w, inner ℂ (H k v) w = inner ℂ v (H k w)

def chargeInvariant (f : Family) : Prop := ∀ k, Commute (f.H k) (jz (f.sites k))

def ordered (f : Family) (β : ℝ) : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
    c * (f.sites k : ℝ)^2 ≤ gibbs (f.H k) ((jx (f.sites k))^2 + (jy (f.sites k))^2) β) ∧
  Tendsto (fun k => gibbs (f.H k) ((jz (f.sites k))^2) β / (f.sites k : ℝ)^2) atTop (𝓝 0)

/-- A unit readout direction orthogonal to the full mean, with Wineland
ratio at most q. The cross-multiplied inequality avoids division by zero. -/
def squeezeWitness {N : ℕ} (ψ : Space N) (q : ℝ) : Prop :=
  let X := expval (jx N) ψ
  let Y := expval (jy N) ψ
  let Z := expval (jz N) ψ
  let M2 := X^2 + Y^2 + Z^2
  0 < M2 ∧ ∃ u v w : ℝ, u^2+v^2+w^2=1 ∧ u*X+v*Y+w*Z=0 ∧
    N * variance ((u:ℂ) • jx N + transverse N v w) ψ ≤ q*M2

def scalableQuench (f : Family) (β : ℝ) : Prop :=
  ∃ (ψ : (k : ℕ) → Space (f.sites k)) (t : ℕ → ℝ) (C K ν b : ℝ),
    0 < C ∧ 0 < K ∧ 0 < ν ∧ 0 ≤ b ∧
    (∀ k, IsProduct (ψ k) ∧ ‖ψ k‖=1) ∧
    Tendsto (fun k => (expval (f.H k) (ψ k) - gibbs (f.H k) (f.H k) β) /
      (f.sites k:ℝ)) atTop (𝓝 0) ∧
    ∀ᶠ k in atTop, 0 ≤ t k ∧ t k ≤ K*(f.sites k:ℝ)^b ∧
      squeezeWitness (Protection.schrodinger (f.H k) (t k) (ψ k)) (C/(f.sites k:ℝ)^ν)

/-- Instantiate 'admissible' with a precisely specified class of interactions
and dynamical hypotheses. Taking all families gives the unrestricted version
tested by the guarded construction in the note. -/
def statement (admissible : Family → Prop) : Prop :=
  ∀ f, admissible f → chargeInvariant f → ∀ β, 0 < β → ordered f β → scalableQuench f β

end Squeezing.Conjecture
