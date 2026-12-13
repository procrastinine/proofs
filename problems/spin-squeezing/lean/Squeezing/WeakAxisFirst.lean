module

public import Squeezing.WeakAxisPeriodic
public import Squeezing.WeakAxisAngularCycle
public import Squeezing.WeakAxisMinimumOptimum
public import Squeezing.WeakAxisMinimumCriterion

@[expose] public section

/-!
# The first squeezing minimum of the physical spin-half quench
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} {g c h t a : ℝ} {v w : Space N}


open _root_.Filter
open scoped Topology
open GraphCost (quench)
open CubicTime (scale)
open MixedNoise (magnetization)
open Minimum (horizon optimum Minimizer)
open Angular (Graph weak)

variable {n : ℕ → ℕ} {A : ∀ i, Op (n i+2)} {b γ δ : ℕ → ℝ} {d : ℝ}

/-- The minimum is attained among actual spin readings, with a nonzero
mean. Times range from zero to the shear horizon N^(5/6). -/
structure FirstMinimum (n : ℕ → ℕ) (A : ∀ i, Op (n i+2)) (b : ℕ → ℝ) : Prop where
  attained : ∀ᶠ i in atTop, IsLeast {q : ℝ | ∃ τ : ℝ, 0 ≤ τ ∧ b i*τ/2 ≤ horizon (n i) ∧
    squeezeWitness (Protection.schrodinger (A i) τ (plusX (n i+2))) q} (optimum (A i) (b i))
  times : ∀ t : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ t i ∧ b i*t i/2 ≤ horizon (n i)) →
    ((∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧ ∀ᶠ i in atTop,
      squeezeWitness (Protection.schrodinger (A i) (t i) (plusX (n i+2))) (q i)) ↔
        Tendsto (fun i => b i*t i/2) atTop atTop ∧
        Tendsto (fun i => b i*t i/2/Real.sqrt (particles (n i))) atTop (𝓝 0))
  curve : ∀ κ : ℝ, 0 < κ → ∀ t : ℕ → ℝ,
    Tendsto (fun i => (b i*t i/2)/scale (n i)) atTop (𝓝 κ) →
    Tendsto (fun i => scale (n i)^2 * Mixed.cost (quench (A i) (t i))) atTop
      (𝓝 (1/κ^2+κ^4/6)) ∧
    Tendsto (fun i => magnetization (quench (A i) (t i))) atTop (𝓝 1)
  value : Tendsto (fun i => particles (n i)^(2/3:ℝ) * optimum (A i) (b i)) atTop
    (𝓝 ((3:ℝ)^(2/3:ℝ)/2))
  timing : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ τ, Minimizer (A i) (b i) τ →
    |(b i*τ/2)/scale (n i) - (3:ℝ)^(1/6:ℝ)| < ε

theorem Minimum.Protocol.first (p : Minimum.Protocol n A b δ) : FirstMinimum n A b := by
  refine ⟨p.witness_minimum,fun _ h => p.witness_iff h,?_,p.sharp_limit,fun _ h => p.uniform_time h⟩
  intro κ hκ t ht
  exact ⟨(p.curve hκ ht).1,(p.curve hκ ht).2.2⟩

/-- Arbitrary spatial graphs with uniform form bounds and a common
positive lower bound on the axial row. -/
theorem graph_first (hn : Tendsto n atTop atTop) (hb : weak n b)
    (hG : ∀ᶠ i in atTop, ∃ (K : Op (n i+2)) (W : Mat (n i+2)),
      Graph K W (γ i) d ∧ 1 ≤ d*γ i ∧ A i = K + (b i:ℂ) • component Z W) :
    FirstMinimum n A (fun i => 2*γ i*b i) :=
  (Angular.graph_protocol hn hb hG).first

/-- Actual nearest-neighbor chain, with every bond counted once. -/
theorem ring_first (hn : Tendsto n atTop atTop) (hb : weak n b) :
    FirstMinimum n (fun i => WeakAxis.generator (n i+2) (b i)) (fun i => 2*b i) :=
  (Angular.ring_protocol hn hb).first

namespace Periodic
open Torus (Point)
variable {L : ℕ → ℕ} [∀ i, NeZero (L i)] {D : ℕ} {α : ℝ}

theorem summable_first (hn : Tendsto n atTop atTop) (e : ∀ i, Fin (n i+2) ≃ Point D (L i))
    (hd : 0 < D) (ha : (D:ℝ) < α) (hb : weak n b) :
    FirstMinimum n (fun i => powerHamiltonian (e i) α (b i)) b :=
  (protocol hn e hd ha hb).first

/-- On every periodic square of side i+2 the XY exchange is the inverse
cube of the shortest distance, with unit row sum. There are no
assumptions on the dynamics or the state at positive time. -/
theorem dipolar_first (ha : 23/12 < a) :
    FirstMinimum square (fun i => dipole i (particles (square i)^(-a)))
      (fun i => particles (square i)^(-a)) :=
  (dipole_power ha).first

end Periodic
end Squeezing.WeakAxis
