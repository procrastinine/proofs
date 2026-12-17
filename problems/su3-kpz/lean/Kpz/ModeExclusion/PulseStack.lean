import Kpz.ModeExclusion.PulseBounded
import Kpz.ModeExclusion.PulseSingleCost

/-!
# Motion of a scalar pulse under signed Poisson samples

The nonlinear estimate uses only a spin second moment at each dyadic
fraction of the sample rate and a first moment of the one-mark error.
-/
noncomputable section

open Matrix Finset Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.LaxFamily
open scoped InnerProductSpace

namespace Kpz.ModeExclusion.Quantum

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d}
  {T U : Hs d →L[ℂ] Hs d} {A B : Fin n → Hs d}
open MeasureTheory
open Kpz.ModeExclusion.Poisson
open scoped NNReal
variable {X : Type} [MeasurableSpace X] {F : Collection X S}
open RectangleModule
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {a s : ℕ}
  (hS : IsDefiningSU S) (R : RectangleModule ι d a s)
  (ha : a < d) (ha₁ : 1 ≤ a) (hs : 1 ≤ s)
  {idx : X → RowIndex d × Bool} {v : X → ℝ} {active : Set X}

include hs in
theorem scalar_stack {ν : Measure X} [IsProbabilityMeasure ν]
    (hi : Measurable idx) (hv : Measurable v) (he : MeasurableSet active)
    (hw : ∀ x ∈ active, 2*rowWidth (idx x).1 ≤ halfWidth a s)
    {k : ℕ} (hk : 1 ≤ k) (m L : ℕ) (ρ : ℝ≥0) (J : ℕ)
    (hρ : (ρ:ℝ) ≤ 2^J) {B : ℝ}
    (hb : ∀ j ≤ J, Poisson.cost ν (fun l => price k (halfWidth a s) ((selected hS idx v active).spin l))
        (ρ/2^j) ≤ B/2^j)
    {g : X → ℝ} (hg : Integrable g ν)
    (hc : ∀ x, active.indicator
      (fun y => thinCost S (halfWidth a s) (rowWidth (idx y).1) (v y) k m) x ≤ g x) :
    let F := selected hS idx v active
    let Y := ramp hS R ha₁ ha k m L
    (∫ p, ‖observe d (F.transform (rows p.1 p.2) Y - Y)‖ ∂sampleLaw ρ ν) ≤
      (ρ:ℝ) * (∫ x, g x ∂ν) + ((J+1)/2 + 3*Real.exp 1/2)*B + (n*spinFactor S)^2/2 := by
  intro F Y
  have hr : 0 < halfWidth a s := by unfold halfWidth; positivity
  have ht := spin_rectangle hS R ha ha₁ hs 0
  have hm := Collection.measurable_selected hS hi hv he
  have hu := selected_commute hS R ha.le ha₁ idx v active
  let P := F.assembly ht hu k m L (halfWidth a s) (observe d Y)
  have hp : P.MeasurableCosts := hm.costs ht hu k m L _ Y (selected_uniform hS hr k hw v)
  have hs₁ (x : X) : P.remainder [x] ≤ g x + P.spin [x] := by
    dsimp only [P]
    rw [Collection.assembly_error,Collection.assembly_spin]
    change discrepancy (F.valid x).regular (spinCut hS R ha.le ha₁ 0) (F.spin [x]) k m L (halfWidth a s) (observe d Y) ≤ _
    rw [F.spin_single]
    exact (selected_error hS R ha ha₁ hs hw v hk m L x).trans (add_le_add_left (hc x) _)
  have hs₂ : ‖P.D‖ ≤ n*spinFactor S := by
    change ‖field k ((n:ℂ)/(halfWidth a s)) (spinCut hS R ha.le ha₁ 0)‖ ≤ _
    simpa only [Complex.ofReal_natCast] using
      field_norm hr k n (by positivity) (spinCut_norm hS R ha ha₁ 0)
  have h := hp.displacement ρ J hρ hb hg hs₁
  refine le_trans ?_ (h.trans (add_le_add_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hs₂ 2) (by norm_num)) _))
  apply le_of_eq
  refine integral_congr_ae (.of_forall fun p => ?_)
  change ‖observe d (F.transform (rows p.1 p.2) Y - Y)‖ =
    ‖(F.valid_word (rows p.1 p.2)).regular.act (observe d Y) - observe d Y‖
  rw [Regular.act_observe,map_sub]

end Kpz.ModeExclusion.Quantum
