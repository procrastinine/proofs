import Kpz.ModeExclusion.PulsePrice

/-!
# Both spectral tests on one physical law

All observations use the same distribution of oriented rectangular
rows. The active region varies with the lattice spacing, but the
dominating measure does not.
-/
noncomputable section

open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.Profile.Gauge
open scoped ProbabilityTheory NNReal ComplexConjugate

open scoped InnerProductSpace
open Finset
namespace Kpz.ModeExclusion.Quantum

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
    {f g : ℝ × Ω → ℂ} {N x y t a : ℝ}
variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η K H L δ u v A : ℝ}
  {C : Cutoff} {B : ℝ} {hb : UniformBounds C d B}
  {J : JointRows hS q Q κ}
variable {D : ChargeSpectrum Q κ} {w z : Hs d} {c : ℂ}
    {T R : Hs d →L[ℂ] Hs d} {h : ℝ × Ω → ℂ}
open Poisson
variable {X : Type} {i : Fin n} {idx : X → RowIndex d × Bool}
    {v₀ : X → ℝ} {active : Set X}
variable [MeasurableSpace X] {r : ℝ≥0} {ν : Measure X} [IsProbabilityMeasure ν]
    {F : ℝ × Ω → X → ℂ} {m j : ℕ}

open JointRows
variable [NeZero (d-1)] {R W N₀ H₀ L₀ : ℝ} {τ : ℝ≥0}


def spinWord (hS : IsDefiningSU S) (C : Cutoff) (he : 0 < ε) (N t : ℝ) :=
  selected hS (markIndex he N) (fun p => N*rapidity p)
    (under (quantumRate C d ε N 0 t))

omit [NeZero (d-1)] in
lemma spinWord_measurable (hS : IsDefiningSU S) (C : Cutoff) (he : 0 < ε) (N t : ℝ) :
    (spinWord hS C he N t).MeasurableFields :=
  Collection.measurable_selected hS (measurable_markIndex d he N)
    (measurable_const.mul (measurable_rapidity d))
    (under_measurable (quantumRate_measurable C d ε N 0 t))

omit [NeZero (d-1)] in
lemma Collection.SpinBound.mono {Y : Type} [MeasurableSpace Y] {U : Collection Y S}
    {μ : Measure Y} [IsProbabilityMeasure μ] {b b' : ℝ}
    (h : U.SpinBound μ m N r i b) (hle : b ≤ b') :
    U.SpinBound μ m N r i b' := ⟨h.1,h.2.trans hle⟩

lemma motion_window (hJ : J.Physical) (hz : CutSignal J.spectrum c z h)
    (hs : J.VectorScale hb H δ N) (hw : Cell.Window C d B ε N) (t : ℝ) (m j : ℕ) :
    let ρ := Cell.law d hb.one ε 0 t
    (∫ b, (spinWord hS C hw.positive N t).motion N t (spread (m*j) z) b
      ∂sampleLaw ρ.mass ρ.normalize) ≤
      4*‖c‖^2*(2*N^2*weightedCost κ N (meshWeight m j)
        (J.relativeMean hb hw.positive N 0 t)) := by
  have hv := hs.conclusion hw.positive hw.small hw.wide
    (le_refl (J.windowCost hb hw.positive N 0 t)) hs.large zero_lt_one
  let w := hw.distribution Q zero_lt_one hs.large 0 t
  intro ρ
  simp only [relativeMean,neg_zero]
  exact sampled_error hJ hz (r:=ρ.mass) (ν:=ρ.normalize) (N:=N) (t:=t)
    (markIndex hw.positive N) (fun p => N*rapidity p) (under (quantumRate C d ε N 0 t))
    (J.marked_measurable w) hv.joint hw.scale m j

theorem spin_bound_window {J : JointRows hS (S.V.T i) Q κ}
    (hs : J.VectorScale hb H δ N) (hw : Cell.Window C d B ε N)
    (m j : ℕ) (t : ℝ) (τ : ℝ≥0) :
    let ρ := Cell.law d hb.one ε 0 t
    (spinWord hS C hw.positive N t).SpinBound ρ.normalize (m*j) N (τ*ρ.mass) i
      (2*S.V.cT*weightedCost κ N (meshWeight (m*j) 1)
        (meanProduct (τ*ρ.mass) ρ.normalize (J.windowField C hw.positive N 0 t))) := by
  intro ρ
  let w := hw.distribution Q zero_lt_one hs.large 0 t
  have hrow : RowBound N H κ (J.windowField C hw.positive N 0 t) :=
    (J.marked_action w).rowBound J.hermitian J.traceless hs.test.scale
      hs.budget.quantum (J.marked_measurable w) (J.marked_unit w)
  exact spinBound_of_grid J (measurable_markIndex d hw.positive N)
    ((measurable_const (a:=N)).mul (measurable_rapidity d))
    (under_measurable (quantumRate_measurable C d ε N 0 t)) hrow hw.scale
    (τ*ρ.mass) ρ.normalize (m*j)

omit [IsMarkovKernel κ] in
lemma list_nonneg (J : JointRows hS q Q κ) (hb : UniformBounds C d B) (he : 0 < ε)
    (N t : ℝ) (p : ℝ × Ω) :
    (J.listCoordinates hb he N 0 t p).1 = J.ω p ∧
      (J.listCoordinates hb he N 0 t p).2.2.1 = N^3*J.band C 1 (ε*N) p ∧
      0 ≤ (J.listCoordinates hb he N 0 t p).2.2.2 := by
  refine ⟨rfl,rfl,?_⟩
  simp only [listCoordinates,coordinates]
  apply poissonLoss_nonneg
  exact J.field_unit _ _ _ p

theorem window_thin (hs : J.VectorScale hb H δ N) (hw : Cell.Window C d B ε N)
    (hh : qᴴ = q) (hq : q ≠ 0) (ht : trace q = 0)
    (hc : Constants d B L₀ H₀)
    (hr : 0 < R) (ht' : R^3 = τ*t*N^3) (hwave : ∀ p, wave q R p ≤ W)
    (m j : ℕ) :
    let w := hw.distribution Q zero_lt_one hs.large 0 t
    weightedCost κ N (meshWeight (m*j) 1)
        (meanProduct (τ*w.r) w.ν (J.marked w)) ≤
      (τ*(H₀*|t| *N^4*ε)+2*R^4*W)*((m*j:ℕ):ℝ)⁻¹/N^2 +
      4*weightedCost κ N (meshWeight m j) (J.relativeMean hb hw.positive N 0 (τ*t)) := by
  intro w
  have he := hw.samples Q zero_lt_one hs.large 0 t
  have hi := (hs.raw hw.positive hw.small hw.wide le_rfl
    (one_le_rpow hs.test.scale (by norm_num)) 0 (τ*t)).1
  have h₁ := thinned_cost (J:=J) (τ:=τ) (t:=t) (ε:=ε) (N:=N) (F:=J.marked w) (r:=w.r) (ν:=w.ν) hh hq ht hc hb hw.wide hs.test.scale
    (J.marked_measurable w) (J.marked_unit w)
    (J.marked_loss w hb hw.wide hs.test.scale he)
    (J.sampled_coordinates w hb hw.wide he)
    (Z:=J.listCoordinates hb hw.positive N 0 (τ*t))
    (list_nonneg J hb hw.positive N (τ*t))
    hi (J.window_deviation hw 0 (τ*t)) hr ht' hwave m j
  exact h₁

theorem spin_window {J : JointRows hS (S.V.T i) Q κ}
    (hs : J.VectorScale hb H δ N) (hw : Cell.Window C d B ε N)
    (hh : (S.V.T i)ᴴ = S.V.T i) (hq : S.V.T i ≠ 0) (ht : trace (S.V.T i) = 0)
    (hc : Constants d B L₀ H₀)
    (hr : 0 < R) (ht' : R^3 = τ*t*N^3) (hwave : ∀ p, wave (S.V.T i) R p ≤ W)
    (m j : ℕ) :
    let ρ := Cell.law d hb.one ε 0 t
    (spinWord hS C hw.positive N t).SpinBound ρ.normalize (m*j) N (τ*ρ.mass) i
      (2*S.V.cT*((τ*(H₀*|t| *N^4*ε)+2*R^4*W)*((m*j:ℕ):ℝ)⁻¹/N^2 +
      4*weightedCost κ N (meshWeight m j) (J.relativeMean hb hw.positive N 0 (τ*t)))) := by
  intro ρ
  exact (spin_bound_window hs hw m j t τ).mono
    (mul_le_mul_of_nonneg_left (window_thin hs hw hh hq ht hc hr ht' hwave m j)
      (mul_nonneg (by norm_num) S.cV_pos.le))

end Kpz.ModeExclusion.Quantum
