module

public import Squeezing.WeakAxisFinite

@[expose] public section

/-!
# Scalable Wineland squeezing from a single polarized product quench
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} {g c h t a : ℝ} {v w : Space N}

open Filter DiffuseSpin MixedNoise
open scoped Topology
variable {n r b : ℕ → ℕ} [∀ i, NeZero (n i)] {g a h t : ℕ → ℝ}

/-- All hypotheses are tests on the system sizes, couplings and times. -/
structure Run (n r b : ℕ → ℕ) (g a h t : ℕ → ℝ) : Prop where
  growing : Tendsto n atTop atTop
  window : ∀ᶠ i in atTop, Window (n i) (r i) (b i) (g i) (a i) (h i)
  time : Tendsto t atTop atTop
  tilt : Tendsto (fun i => g i*t i) atTop atTop
  small : Tendsto (fun i => accuracy (n i) (b i) (g i) (a i) (t i)) atTop (𝓝 0)

namespace Run
variable (p : Run n r b g a h t)
include p

theorem tracking :
    Tracking (fun i => output (generator (n i) (g i)) 1 (t i)) (fun _ => 1)
      (fun i => g i*t i)
      (fun i => accuracy (n i) (b i) (g i) (a i) (t i)) := by
  refine ⟨p.window.mono fun _ hi => hi.finite _,Eventually.of_forall fun _ => one_pos,
    Eventually.of_forall fun _ => le_rfl,?_⟩
  simpa only [div_one] using p.small

theorem law :
    Vanishing (fun i => GraphCost.quench (generator (n i) (g i)) (t i)) ∧
      Tendsto (fun i => (g i*t i)^2 *
        Mixed.cost (GraphCost.quench (generator (n i) (g i)) (t i))) atTop (𝓝 1) := by
  have hr := p.tracking.clock (d:=2) (by norm_num) (t:=fun i => g i*t i)
    (fun i => by simp [DiffuseSpin.shear]) one_pos tendsto_const_nhds p.tilt
  norm_num [pure_output] at hr
  exact hr

theorem signal :
    Tendsto (fun i => magnetization (GraphCost.quench (generator (n i) (g i)) (t i)))
      atTop (𝓝 1) := by
  simpa only [pure_output] using p.tracking.contrast_limit (tendsto_const_nhds (x:=(1:ℝ)))

theorem retained :
    Maintains (fun i => generator (n i) (g i)) (fun _ => 1) t 1 := by
  intro ε hε
  filter_upwards [p.window,p.small.eventually_le_const hε] with i hi he s hs
  have hm : |s| ≤ |t i| := (abs_of_nonneg hs.1).le.trans (hs.2.trans (le_abs_self _))
  exact (hi.signal s).trans ((accuracy_mono hi.positive.le
    (zero_le_one.trans hi.toInterval.large) hm).trans he)

def family (p : Run n r b g a h t) : Conjecture.Family where
  sites := n
  growing := p.growing
  H i := generator (n i) (g i)
  hermitian _ := symmetric _ _

theorem invariant : chargeInvariant p.family := fun _ => generator_charge _ _

theorem polarized : polarizedGainWithin p.family t :=
  Radius.polarized_of_gain p.time p.retained p.law.1

end Run
end Squeezing.WeakAxis
