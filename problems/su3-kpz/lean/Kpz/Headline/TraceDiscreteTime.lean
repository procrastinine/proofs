import Kpz.Headline.TraceCircle
import Kpz.Headline.TraceCauchy
import Kpz.Headline.TraceAnchorSpatial

/-!
# An intrinsic unit-time phase on the cut

The weighted readings at decreasing widths form a Cauchy family after
exponentiation. Each reading differs from the constant phase by a
square-integrable function, so the circle limit gives a measurable
choice of time variable on the same space as the spatial process.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ComplexConjugate NNReal ProbabilityTheory

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data
open Kpz.Profile.Gauge Kpz.LaxFamily Angular.RankOne

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [Nonempty X] {D : Cut Ω} {d : ℕ} [NeZero d] [NeZero (d-1)]
  {Q q : Matrix (Fin d) (Fin d) ℂ}
  {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {u : SignedLaw X}
  {A P T : Ω → ℝ} {κ : Kernel ℝ Y} [IsMarkovKernel κ]
  {n : ℕ} {S : Setting n d} {hS : IsDefiningSU S}
  {J : JointRows hS q Q κ}


open Kpz.Profile.Cut.JointRows

variable {G : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {C : Cutoff} {e x t : ℝ}

lemma Model.oscillation_memLp (h : Model D F q) (hf : Version D F G)
    (C : Cutoff) (he : 0 < e) (he' : e < 1/4) (x t : ℝ) :
    MemLp (oscillation C G e x t-1) 2 D.ν := by
  let := h.finite
  let b := (uniform_bounds C (NeZero.one_le : 1 ≤ d)).choose_spec
  have w := classical_window b he he'
  obtain ⟨L⟩ := (strip hf.measurable hf.unit w x t).lists (hf.isometry h.isometry)
  obtain ⟨ha,hi,_⟩ := L.average
  have hm : AEStronglyMeasurable (oscillation C G e x t-1) D.ν :=
    ((oscillation_measurable hf.measurable he C x t).sub measurable_const).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  refine (hi.const_mul 2).mono' (hm.norm.pow 2) (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hh := chord_le_damped (p := reading C G e x t y) (q := 0) (ha y)
  simp only [sub_zero,show UniformColour.phase 0 = 1 by simp [UniformColour.phase]] at hh
  exact hh

def TemporalEstimate (D : Cut Ω) (G : Ω → Fin (d-1) → ℝ × ℝ → ℂ) (C : Cutoff) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ e : ℝ, 0 < e → e < 1/4 →
    Close D.ν (oscillation C G e 0 1) D.velocity (K*e^(1/6:ℝ))

theorem Model.time (h : Model D F q) (hf : Version D F G) (C : Cutoff) :
    ∃ w : Ω → ℝ, Measurable w ∧ TemporalEstimate {D with ω := w} G C := by
  let U := fun u : ℝ => oscillation C G u⁻¹ 0 1
  obtain ⟨K,hK,hc⟩ := h.compare hf C (by norm_num : 1 ≤ (2:ℝ))
  have h₁ (u : ℝ) (hu : 4 < u) : MemLp (U u - 1) 2 D.ν :=
    h.oscillation_memLp hf C (inv_pos.mpr (by linarith)) (small_inv hu) 0 1
  have h₂ (u : ℝ) (_ : 4 < u) (y : Ω) : ‖U u y‖ = 1 :=
    Complex.norm_exp_I_mul_ofReal _
  have h₃ (u v : ℝ) (hu : 4 < u) (hv : u ≤ v) :
      Close D.ν (U u) (U v) (K*u^(-(1/6:ℝ))) := by
    apply hc hu hv
    norm_num
    linarith [Real.one_le_rpow (by linarith : 1 ≤ u) (by norm_num : (0:ℝ) ≤ 1/32)]
  obtain ⟨w,hw,_,ht⟩ := Circle.complete h₁ h₂ h₃
  refine ⟨w,hw,K,hK,?_⟩
  intro e he hu
  have h₄ : 4 < e⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) he,←one_div]
    exact hu
  have hh := ht _ h₄
  dsimp only [U] at hh
  rw [inv_inv,Real.inv_rpow he.le,Real.rpow_neg he.le,inv_inv] at hh
  exact hh

lemma TemporalEstimate.finite (ht : TemporalEstimate D G C)
    (h : Model D F q) (hf : Version D F G) : D.Finite := by
  obtain ⟨K,_,he⟩ := ht
  refine ⟨?_,fun r _ _ => shifted_memLp h.measurable h.scale h.cost r⟩
  intro x
  have ht := (he (1/8) (by norm_num) (by norm_num)).finite
  have hi := h.oscillation_memLp hf C (by norm_num : (0:ℝ) < 1/8) (by norm_num) 0 1
  have hx : MemLp (1-D.space x) 2 D.ν := one_sample h.measurable h.scale h.cost 0 x
  rw [show D.space x-D.velocity = (oscillation C G (1/8) 0 1-D.velocity) -
      (oscillation C G (1/8) 0 1-1) - (1-D.space x) by abel]
  exact (ht.sub hi).sub hx

def translate (D : Cut Ω) (b : ℝ) : Cut Ω :=
  {D with p := fun t => D.p (t+b)}

def shiftedField (G : Ω → Fin (d-1) → ℝ × ℝ → ℂ) (b : ℝ) :=
  fun y i (z : ℝ × ℝ) => G y i (z.1,z.2+b)

def Translated (D : Cut Ω) (G : Ω → Fin (d-1) → ℝ × ℝ → ℂ) (C : Cutoff) : Prop :=
  ∀ b, SpatialEstimate (translate D b) (shiftedField G b) C

end Kpz.Headline.Static
