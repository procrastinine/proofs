module

public import Quench.Three.Dilation.TiltPair

/-!
# Absolute convergence and holomorphic continuation of the two marked arcs

The compact convergence argument needs only a bound on the axial
trace at every pair of positive temperatures. The spatial phases can
therefore be complex whenever both chiral arc lengths stay positive.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic.Dilation

open Filter Topology Real SpinTorus FK Spectral RowSpectrum
open Quench.Potts.Three.Modular
open Contact (Ratio)

local notation "γ₀" => (26/25:ℝ)
local notation "ζ₀" => (9/10:ℝ)
local notation "η₀" => (4/15:ℝ)
local notation "x₀" => (2/15:ℝ)

variable {f : Colour → ℝ} {d x y z b c r B K : ℝ}
  {ι : Type} {l : Filter ι} {v : Ultrafilter ι} {N J M T U : ι → ℕ}

open Complex (I)

variable [∀ i, NeZero (N i)] {S : ∀ i, RowSpectrum Colour (N i)} {w : Weights}

theorem pair_bound {Z W D E : ℂ} (p : Label × Label) (hp : 0 ≤ w p)
    (hx : 0 < x) (hy : 0 < y)
    (hZ : (Z-D).re ∈ Set.Icc x b) (hW : (W-E).re ∈ Set.Icc x b)
    (hD : D.re ∈ Set.Icc y c) (hE : E.re ∈ Set.Icc y c) :
    ‖(w p:ℂ)*pairMode p Z W D E‖ ≤ density w x y p * (exp (2*π*b/15)*exp (2*π*c/15)) := by
  rw [pairMode,norm_mul,norm_mul,Complex.norm_of_nonneg hp,density]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (modeAt_bound p.1 hx hZ hW) (modeAt_bound p.2 hy hD hE)
    (norm_nonneg _) (by positivity)) hp).trans_eq ?_
  simp only [neg_mul]
  ring

namespace Realization

variable (h : Realization v S f w)

include h

theorem pair_summable {Z W D E : ℂ}
    (hZ : 0 < (Z-D).re) (hW : 0 < (W-E).re)
    (hD : 0 < D.re) (hE : 0 < E.re) :
    Summable (fun p => (w p:ℂ)*pairMode p Z W D E) := by
  have hx := lt_min hZ hW
  have hy := lt_min hD hE
  refine ((h.summable hx hy).mul_right (exp (2*π*max (Z-D).re (W-E).re/15)*
    exp (2*π*max D.re E.re/15))).of_norm_bounded ?_
  intro p
  exact pair_bound p (h.nonneg _) hx hy
    ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩
    ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩

theorem pair_analytic {Z W D E : ℂ → ℂ} {u : ℂ}
    (hZ : AnalyticAt ℂ Z u) (hW : AnalyticAt ℂ W u)
    (hD : AnalyticAt ℂ D u) (hE : AnalyticAt ℂ E u)
    (hz : 0 < (Z u-D u).re) (hw : 0 < (W u-E u).re)
    (hd : 0 < (D u).re) (he : 0 < (E u).re) :
    AnalyticAt ℂ (fun v => pairAt w (Z v) (W v) (D v) (E v)) u := by
  obtain ⟨x,b,hx,h₁⟩ := compact_temps hz hw
  obtain ⟨y,c,hy,h₂⟩ := compact_temps hd he
  have ha := ((hZ.continuousAt.sub hD.continuousAt).prodMk_nhds
    (hW.continuousAt.sub hE.continuousAt)).eventually h₁
  have hb := (hD.continuousAt.prodMk_nhds hE.continuousAt).eventually h₂
  obtain ⟨ε,hε,hU⟩ := Metric.mem_nhds_iff.mp
    ((ha.and hb).and ((hZ.eventually_analyticAt.and hW.eventually_analyticAt).and
      (hD.eventually_analyticAt.and hE.eventually_analyticAt)))
  have hs := (h.summable (show 0 < 2*x by positivity) (show 0 < 2*y by positivity)).mul_right
    (exp (2*π*b/15)*exp (2*π*c/15))
  refine (Complex.differentiableOn_tsum_of_summable_norm
    (F := fun p v => (w p:ℂ)*pairMode p (Z v) (W v) (D v) (E v)) (U := Metric.ball u ε)
    hs ?_ Metric.isOpen_ball ?_).analyticAt (Metric.ball_mem_nhds _ hε)
  · intro p t ht
    obtain ⟨⟨h₃,h₄⟩,h₅,h₆⟩ := (hU ht).2
    exact DifferentiableAt.differentiableWithinAt (by
      unfold pairMode modeAt Modular.turn
      have ha' := h₃.differentiableAt
      have hb' := h₄.differentiableAt
      have hc' := h₅.differentiableAt
      have hd' := h₆.differentiableAt
      fun_prop)
  intro p t ht
  obtain ⟨⟨h₃,h₄⟩,h₅,h₆⟩ := (hU ht).1
  exact pair_bound p (h.nonneg _) (by positivity) (by positivity) h₃ h₄ h₅ h₆

theorem angled_analytic {P Q s t : ℝ} {u : ℂ} (hp : 0 < P)
    (ht : t ∈ Set.Ioo 0 Q) (hu : |u.im| < π/2) :
    AnalyticAt ℂ (angled w P Q s t) u := by
  have hl : 0 < (Complex.exp u).re := by
    rw [Complex.exp_re]
    exact mul_pos (exp_pos _) (cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hu).1],
      (abs_lt.mp hu).2⟩)
  have hr : 0 < (Complex.exp (-u)).re := by
    rw [Complex.exp_re,Complex.neg_im,cos_neg]
    exact mul_pos (exp_pos _) (cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hu).1],
      (abs_lt.mp hu).2⟩)
  unfold angled
  apply h.pair_analytic <;> try fun_prop
  all_goals
    simp only [Complex.sub_re,Complex.add_re,Complex.re_ofReal_mul,Complex.I_re,
      mul_zero,add_zero,sub_zero]
  · exact sub_pos.mpr (mul_lt_mul_of_pos_right (div_lt_div_of_pos_right ht.2 hp) hl)
  · exact sub_pos.mpr (mul_lt_mul_of_pos_right (div_lt_div_of_pos_right ht.2 hp) hr)
  · exact mul_pos (div_pos ht.1 hp) hl
  · exact mul_pos (div_pos ht.1 hp) hr

end Realization

end Quench.Potts.Three.Magnetic.Dilation
