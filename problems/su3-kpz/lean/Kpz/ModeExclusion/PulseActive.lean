import Kpz.ModeExclusion.PulseTail
import Kpz.ModeExclusion.PulsePassage

/-!
# First moment of the one-row error

Only active marks contribute to the displacement. The dominating
distribution is normalized once, independently of the resolution N.
-/
noncomputable section
open Filter Topology MeasureTheory Real Set
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.LaxFamily
open scoped NNReal ENNReal

namespace Kpz.ModeExclusion.Quantum

variable {d n k m : ℕ} {S : Kpz.LaxFamily.Setting n d}
    {N b v ε δ C H B t s : ℝ} {c : Cutoff}


variable (w : Cell.Window c d B ε N)

include w in
lemma width_control (hd : (d:ℝ) ≤ ε*N)
    {y : Cell.Mark d} (hy : y ∈ under (quantumRate c d ε N 0 t)) :
    0 < rowWidth (markIndex w.positive N y).1 ∧
    rowWidth (markIndex w.positive N y).1 ≤ 2*ε*N ∧
    2*rowWidth (markIndex w.positive N y).1 ≤ N := by
  have hn := w.scale
  have he := w.positive
  have hl := (w.active_width hy).1
  have hs := label_in_slab w.positive y
  have hu : (width N (label w.positive y):ℝ) ≤ N*(3*ε) :=
    (Nat.floor_le (mul_nonneg hn.le (slab_bounds he w.small hs).1.le)).trans
      (mul_le_mul_of_nonneg_left hs.2 hn.le)
  have ha : ((y.1.1.1.val + 1 : ℕ):ℝ) ≤ d := by exact_mod_cast (height_lt y.1.1.1).le
  rw [rowWidth,markIndex]
  simp only [Nat.sub_add_cancel hl,RectangleModule.halfWidth]
  refine ⟨by positivity,by linarith,?_⟩
  linarith only [ha,hu,hd,mul_lt_mul_of_pos_right w.small hn]

def oneFactor (S : Kpz.LaxFamily.Setting n d) (B t : ℝ) :=
  envelopeFactor S * (2*B*|t|) * (5*(Fintype.card (Cell.Class d):ℝ))

def activeCost (S : Kpz.LaxFamily.Setting n d) (c : Cutoff)
    (N ε t δ : ℝ) (m : ℕ) :=
  (under (quantumRate c d ε N 0 t)).indicator
    (fun y => pulseEnvelope S N ε δ m (rapidity y))

lemma majorant_pos [NeZero (d-1)] (hb : 1 ≤ B) (he : 0 < ε) (t : ℝ) :
    0 < ((Cell.law d hb ε 0 t).mass:ℝ) := by
  rw [Cell.law,Density.integral_mass,majorant_mass,marginal,slab,Real.volume_real_Icc,
    max_eq_left (by linarith : 0 ≤ 3*ε-ε/2),scaleBound]
  have hc := Fintype.card_pos (α:=Cell.Class d)
  have hx : 0 < 3*ε-ε/2 := by linarith
  positivity

include w in
theorem active_cost [NeZero (d-1)] (S : Kpz.LaxFamily.Setting n d)
    (hδ : 0 < δ) (m : ℕ) (t : ℝ) :
    let ρ := Cell.law d w.bounds.one ε 0 t
    let G := activeCost S c N ε t δ m
    Integrable G (ρ.normalize : Measure (Cell.Mark d)) ∧
      (ρ.mass:ℝ)*(∫ p, G p ∂(ρ.normalize : Measure (Cell.Mark d))) ≤
        oneFactor S B t * (N/√m) * (δ/ε) := by
  intro ρ G
  let F := fun y : Cell.Label d => pulseEnvelope S N ε δ m y.2.2
  let U := envelopeFactor S * (N/√m) * δ
  have hn := w.scale
  have he := w.positive
  have h₁ := w.bounds.one
  have hp := envelopeFactor_pos S
  have hu : 0 ≤ U := by unfold U;positivity
  have hf (y) : 0 ≤ F y := mul_nonneg hu (sq_nonneg _)
  have hm : Measurable F := by unfold F pulseEnvelope; fun_prop
  have hq := w.quantum_density 0 t
  have ha (y) : quantumRate c d ε N 0 t y * F y ≤
      U * (2*B*|t|/ε) * widthTail ε y := by
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (window_tail w t y) hu)
    unfold F pulseEnvelope U
    exact le_of_eq (by ring)
  obtain ⟨ht,ht'⟩ := widthTail_mass d he
  have hb' := ht.const_mul (U * (2*B*|t|/ε))
  have hi : Integrable (fun y => quantumRate c d ε N 0 t y * F y) (base d) :=
    hb'.mono' (hq.measurable.mul hm).aestronglyMeasurable (.of_forall fun y => by
      rw [Real.norm_of_nonneg (mul_nonneg (hq.nonneg y) (hf y))]
      exact ha y)
  obtain ⟨hi',he'⟩ := active_integral (majorant_density d w.bounds.one ε 0 t) hq
    (w.quantum_le 0 t) (majorant_pos (d:=d) w.bounds.one he t) hm hf hi
  refine ⟨hi',he'.le.trans ((integral_mono hi hb' ha).trans_eq ?_)⟩
  rw [integral_const_mul,ht']
  unfold U oneFactor
  ring

end Kpz.ModeExclusion.Quantum
