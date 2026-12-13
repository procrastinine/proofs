module

public import Kpz.Profile.WavePainleveTiltBounds
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Joint continuity on bounded spatial and edge intervals
-/

@[expose] public section

noncomputable section

open Set Filter Real MeasureTheory
open scoped Topology Interval

namespace Kpz.Profile.Painleve.Tilt

variable (T : Tilt) {y s u : ℝ}

def box (u : ℝ) := Icc (-u) u ×ˢ Icc (0:ℝ) 1

lemma compact (u : ℝ) : IsCompact (box u) := isCompact_Icc.prod isCompact_Icc

private lemma growth (hy : y ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (-u) u) :
    T.X y s ≤ exp u := by
  have hu : 0 ≤ u := by linarith only [hs.1,hs.2]
  apply ((T.pair hy.1).growth s).trans
  apply exp_le_exp.mpr
  unfold phase
  linarith only [mul_le_mul_of_nonneg_right hs.2 hy.1,mul_le_mul_of_nonneg_left hy.2 hu,
    pow_nonneg hy.1 3,hu]

private lemma derivatives (hy : y ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (-u) u) :
    |y*T.X y s/2 + T.q s*T.Y y s| ≤ (1+T.q (-u))*exp u ∧
    |T.q s*T.X y s - y*T.Y y s/2| ≤ (1+T.q (-u))*exp u := by
  have h := T.pair hy.1
  have hx := h.left s
  have hw := h.right s
  have hq := (T.scalar.positive s).le
  have hr := T.scalar.decreasing hs.1
  have ha := T.growth hy hs
  have hb := (h.ordered T.scalar hy.1 s).trans ha
  have hc := mul_le_mul hr ha hx (T.scalar.positive (-u)).le
  have hd := mul_le_mul hr hb hw (T.scalar.positive (-u)).le
  have he := mul_le_mul hy.2 ha hx zero_le_one
  have hf := mul_le_mul hy.2 hb hw zero_le_one
  constructor <;> apply abs_le.mpr <;> constructor <;>
    linarith only [hc,hd,he,hf,mul_nonneg hy.1 hx,mul_nonneg hy.1 hw,
      mul_nonneg hq hx,mul_nonneg hq hw,exp_pos u]

lemma jointX (u : ℝ) : ContinuousOn (fun w : ℝ × ℝ => T.X w.2 w.1) (box u) := by
  let C : NNReal := ⟨(1+T.q (-u))*exp u, by have := T.scalar.positive (-u); positivity⟩
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith _ C
    (fun s _ => (T.continuous_X s).mono Icc_subset_Ici_self) ?_
  intro y hy
  refine (convex_Icc (-u) u).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun s _ => ((T.pair hy.1).first s).hasDerivWithinAt) ?_
  intro s hs
  change ‖y*T.X y s/2 + T.q s*T.Y y s‖ ≤ _
  rw [Real.norm_eq_abs]
  exact (T.derivatives hy hs).1

lemma jointY (u : ℝ) : ContinuousOn (fun w : ℝ × ℝ => T.Y w.2 w.1) (box u) := by
  let C : NNReal := ⟨(1+T.q (-u))*exp u, by have := T.scalar.positive (-u); positivity⟩
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith _ C
    (fun s _ => (T.continuous_Y s).mono Icc_subset_Ici_self) ?_
  intro y hy
  refine (convex_Icc (-u) u).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun s _ => ((T.pair hy.1).second s).hasDerivWithinAt) ?_
  intro s hs
  change ‖T.q s*T.X y s - y*T.Y y s/2‖ ≤ _
  rw [Real.norm_eq_abs]
  exact (T.derivatives hy hs).2

lemma continuous_q : Continuous T.q := continuous_iff_continuousAt.mpr
  fun s => (T.scalar.first s).continuousAt

lemma continuous_v : Continuous T.v := continuous_iff_continuousAt.mpr
  fun s => (T.scalar.second s).continuousAt

def Joint (u : ℝ) (f : ℝ → ℝ → ℝ) :=
  ContinuousOn (fun w : ℝ × ℝ => f w.2 w.1) (box u)

lemma jointG (u : ℝ) : Joint u T.G := by
  have hx := T.jointX u
  have hw := T.jointY u
  have hq := T.continuous_q
  have hv := T.continuous_v
  unfold Joint G P R
  fun_prop

lemma jointJ (u : ℝ) : Joint u T.J := by
  have hx := T.jointX u
  have hw := T.jointY u
  have hq := T.continuous_q
  unfold Joint J P R
  fun_prop

lemma jointK (u : ℝ) : Joint u T.K := by
  have hx := T.jointX u
  have hw := T.jointY u
  have hq := T.continuous_q
  have hv := T.continuous_v
  unfold Joint K P p
  fun_prop

end Kpz.Profile.Painleve.Tilt
