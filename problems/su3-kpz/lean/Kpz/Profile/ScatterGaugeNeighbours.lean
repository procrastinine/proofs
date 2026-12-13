import Kpz.Profile.ScatterGaugeVectorPower
import Kpz.Profile.ScatterGaugeVectorScale

/-!
# Comparison of neighbouring Green windows

Only the classical cost of the tagged list is shared between lattice
scales. No common joint spectrum at two different lattice scales is
needed. The weight of the two damping errors is included in the list
cost on both sides.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Cut.JointRows
open Scatter Scatter.Cell Gauge

variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N x t k K B R H L δ u v A : ℝ}
  {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {ν : Measure X} [IsProbabilityMeasure ν] {r : ℝ≥0}
  {κ : Kernel ℝ Ω} [IsMarkovKernel κ] {F : ℝ × Ω → X → ℂ}
  {Z : ℝ × Ω → PhaseState} {μ : Measure PhaseState} [IsProbabilityMeasure μ]
variable {C : Cutoff} [NeZero (d-1)] (J : JointRows hS q Q κ)

def jointCost (hb : UniformBounds C d B) (he : 0 < ε) (hη : 0 < η) (N x t : ℝ) :=
  expense κ N (J.windowMean hb he N x t * J.windowMean hb hη N (-x) (-t))

def continuumCost (Q : Matrix (Fin d) (Fin d) ℂ)
    (hb : UniformBounds C d B) (he : 0 < ε) (hη : 0 < η) (x t : ℝ) :=
  ((windowLaw C d hb.one he x t).both (windowLaw C d hb.one hη (-x) (-t))).cost Q

structure VectorTheory (hb : UniformBounds C d B) (H δ A : ℝ) : Prop where
  one : 1 ≤ H
  power : ComparisonPower A δ
  scales : ∀ u : ℝ, 4 < u → ∀ N : ℝ, u^A ≤ N → J.VectorScale hb H δ N

variable {J} {hb : UniformBounds C d B}

theorem DerivativeEstimate.theory (h : J.DerivativeEstimate C)
    (hb : UniformBounds C d B) (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0) :
    ∃ H δ A : ℝ, J.VectorTheory hb H δ A := by
  obtain ⟨H,δ,hh',hd,h⟩ := h.vector_scales hb hh ht hq
  obtain ⟨A,ha,hA⟩ := power_above hd h
  exact ⟨H,δ,A,hh',ha,hA⟩

namespace VectorTheory

variable (h : J.VectorTheory hb H δ A)
include h

lemma window (hu : 4 < u) (hn : u^A ≤ N) (hv : u ≤ v) (hv' : v ≤ 2*u) :
    Cell.Window C d B v⁻¹ N := by
  have hv₁ : 4 < v := hu.trans_le hv
  exact (h.scales _ hu _ hn).window (by positivity) (small_inv hv₁)
    (h.power.wide hu hn (by linarith) hv')

lemma direct (hu : 4 < u) (hn : u^A ≤ N) (hv : u ≤ v) (hv' : v ≤ 2*u)
    (hL : 1 ≤ L) (hn' : N ≤ (2*u)^A) (hx : 1+|x|+|t| ≤ L*u^(1/32:ℝ)) :
    J.windowCost hb (inv_pos.mpr (by linarith : 0 < v)) N x t ≤ windowRemainder A H L * u^(-(1/3:ℝ)) := by
  have w := h.window hu hn hv hv'
  have h' := h.scales _ hu _ hn
  have hK := one_le_rpow (by linarith : 1 ≤ u) (by norm_num : (0:ℝ) ≤ 1/2)
  exact (h'.raw w.positive w.small w.wide hK (h.power.admissible hu hn) x t).2.trans
    (raw_budget hu hv h.power.growth h.one hL h'.test.scale hn' hx)

theorem paired (hu : 4 < u) (hn : u^A ≤ N) (hv : u ≤ v) (hv' : v ≤ 2*u)
    (hL : 1 ≤ L) (hx : 1+|x|+|t| ≤ L*u^(1/32:ℝ)) :
    let h₁ := inv_pos.mpr (by linarith : 0 < u)
    let h₂ := inv_pos.mpr (by linarith : 0 < v)
    Integrable (deviation (J.windowMean hb h₁ N x t * J.windowMean hb h₂ N (-x) (-t)))
      (brillouin ⊗ₘ κ) ∧
    |J.jointCost hb h₁ h₂ N x t - continuumCost Q hb h₁ h₂ x t| ≤
      windowRemainder A H L * u^(-(1/3:ℝ)) := by
  intro h₁ h₂
  have hs := h.scales _ hu _ hn
  have hR := zero_lt_one.trans_le hs.test.lower
  have h₀ : u ≤ 2*u := by linarith
  have h₃ := J.realization (h.window hu hn le_rfl h₀) hR hs.large
    (h.power.separated hu hn h₀) x t
  have h₄ := J.realization (h.window hu hn hv hv') hR hs.large
    (h.power.separated hu hn hv') (-x) (-t)
  simp only [div_inv_eq_mul,abs_neg] at h₃ h₄
  obtain ⟨hi,he⟩ := h₃.estimate_pair h₄ (pairSize_one h.one hu v x t) hs.test hs.budget
  exact ⟨hi,he.trans (pair_budget hu hv hv' h.power.growth h.power.positive h.power.error
    h.one hL hn hx)⟩

theorem splitting (hu : 4 < u) (hn : u^A ≤ N) (hv : u ≤ v) (hv' : v ≤ 2*u)
    (hL : 1 ≤ L) (hx : 1+|x|+|t| ≤ L*u^(1/32:ℝ)) :
    let h₁ := inv_pos.mpr (by linarith : 0 < u)
    let h₂ := inv_pos.mpr (by linarith : 0 < v)
    J.jointCost hb h₁ h₂ N x t ≤ 2*(J.windowCost hb h₁ N x t + J.windowCost hb h₂ N (-x) (-t)) ∧
    J.windowCost hb h₁ N x t ≤ 17*J.jointCost hb h₁ h₂ N x t +
      17/16*J.windowCost hb h₂ N (-x) (-t) := by
  intro h₁ h₂
  have hs := h.scales _ hu _ hn
  have hK := one_le_rpow hs.test.scale (by norm_num : (0:ℝ) ≤ 1/10)
  have w := h.window hu hn le_rfl (by linarith)
  have w' := h.window hu hn hv hv'
  have hi := (hs.raw w.positive w.small w.wide le_rfl hK x t).1
  have hj := (hs.raw w'.positive w'.small w'.wide le_rfl hK (-x) (-t)).1
  have hk := (h.paired hu hn hv hv' hL hx).1
  rw [← J.relativeMean_pair] at hk
  have he := expense_pair (J.relativeMean_le hb h₁ N x t)
    (J.relativeMean_le hb h₂ N (-x) (-t)) hi hj hk N
  rw [J.relativeMean_pair] at he
  exact he

theorem neighbours (hu : 4 < u) (hn : u^A ≤ N) (hv : u ≤ v) (hv' : v ≤ 2*u)
    (hL : 1 ≤ L) (hx : 1+|x|+|t| ≤ L*u^(1/32:ℝ)) :
    J.jointCost hb (inv_pos.mpr (by linarith : 0 < u))
      (inv_pos.mpr (by linarith : 0 < v)) N x t ≤ 6*windowRemainder A H L * u^(-(1/3:ℝ)) := by
  have h₀ : u ≤ 2*u := by linarith
  have hn' : u^A ≤ (2*u)^A :=
    Real.rpow_le_rpow (by linarith) h₀ (by linarith [h.power.growth])
  have hx' : 1+|-x|+|-t| ≤ L*u^(1/32:ℝ) := by simpa only [abs_neg]
  have h₁ := h.direct hu le_rfl le_rfl h₀ hL hn' hx
  have h₂ := h.direct hu le_rfl hv hv' hL hn' hx'
  have h₃ := (h.splitting hu le_rfl hv hv' hL hx).1
  have h₄ := (abs_le.mp (h.paired hu le_rfl hv hv' hL hx).2).1
  have h₅ := (abs_le.mp (h.paired hu hn hv hv' hL hx).2).2
  linarith only [h₁,h₂,h₃,h₄,h₅]

end VectorTheory
end Kpz.Profile.Cut.JointRows
