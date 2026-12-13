import Kpz.Profile.WaveAngleLag
import Kpz.Profile.ScatterFusionLimit

/-!
# Dependence on the rapidity and the imaginary shift

At the endpoint of fusion a transported charge can lose norm. Each
word coefficient is still continuous there, since it is evaluated by
a finite number of applications of the one-site channel. This is the
continuity needed to pass upper bounds for an integral to the endpoint.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {a s : ℕ} (R : RectangleModule ι d a s)

lemma continuous_cut_word {G : ℝ → Gate ι d} (h : Continuous (fun u => (G u).R))
    (P : Matrix ι ι ℂ) (w : Word d) : Continuous (fun u => (G u).bn P 0 w) := by
  by_cases hw : SuppIn (Iic 0) w
  · simp only [bn_apply,bnc,hw,ite_true,bnk,tauA]
    exact continuous_const.mul (continuous_sector_chain h _ _ _ _ continuous_const).matrix_trace
  · simp only [bn_apply,bnc,hw,ite_false]
    exact continuous_const

lemma measurable_cut {G : ℝ → Gate ι d} (h : Continuous (fun u => (G u).R))
    (P : Matrix ι ι ℂ) : StronglyMeasurable (fun u => (G u).bn P 0) := by
  let g (s : Finset (Word d)) := ∑ w ∈ s, fun u => ((G u).bn P 0 w : ℂ) • ew w
  refine stronglyMeasurable_of_tendsto (f := g) atTop (fun s => ?_) (tendsto_pi_nhds.mpr ?_)
  · exact s.stronglyMeasurable_sum fun w _ =>
      ((continuous_cut_word h P w).smul continuous_const).stronglyMeasurable
  · intro u
    have hv := lp.hasSum_single (by norm_num) ((G u).bn P 0)
    simp only [g,Finset.sum_apply,ew,← lp.single_smul,smul_eq_mul,mul_one]
    exact hv

lemma paired_rapidity (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)
    (t : ℝ) (ht : |t| ≤ 1) :
    Continuous (fun u => (R.pairedAsGate ha₀ ha hs u t ht).R) := by
  change Continuous (fun u => fusionGate R.totalSpin R.relativeSpin (halfWidth a s) u t)
  have hc : Continuous (fun u => (pairDen (halfWidth a s) u t : ℂ)⁻¹) := by
    apply Continuous.inv₀
    · unfold pairDen upperPoint
      fun_prop
    intro u
    exact Complex.ofReal_ne_zero.mpr (pairDen_pos (width_ge_one ha₀ hs) ht u).ne'
  refine hc.smul ?_
  unfold fusionNumerator fusionEven fusionOdd
  fun_prop

theorem pairedCut_measurable (q : Matrix (Fin d) (Fin d) ℂ) (i : RowIndex d)
    (t : ℝ) (ht : |t| ≤ 1) :
    StronglyMeasurable (fun u => pairedCut q i u t ht) := by
  let R := exteriorRectangle (row_height i) (i.2+1)
  exact measurable_cut (paired_rapidity R (Nat.succ_pos _) (row_height_lt i)
    (Nat.succ_pos _) t ht) (R.pairCharge q)

theorem pairedRows_measurable (i : RowIndex d) (t : ℝ) (ht : |t| ≤ 1) (x : Hs d) :
    StronglyMeasurable (fun u => pairedRows i u t ht x) := by
  let R := exteriorRectangle (row_height i) (i.2+1)
  exact (stronglyMeasurable_rows (paired_rapidity R (Nat.succ_pos _) (row_height_lt i)
    (Nat.succ_pos _) t ht) x).1

open scoped Matrix.Norms.L2Operator in
lemma paired_shift (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s) (u : ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1) :
    Continuous (fun x => (R.pairedAsGate ha₀ ha hs u (f x) (hb x)).R) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hc : Continuous (fun y => (4 / halfWidth a s) * Real.sqrt |f y ^ 2 - f x ^ 2|) :=
    by fun_prop
  have hl : Tendsto (fun y => (4 / halfWidth a s) * Real.sqrt |f y ^ 2 - f x ^ 2|)
      (𝓝 x) (𝓝 0) := by simpa using hc.tendsto x
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun y => R.pairedGate_modulus ha₀ ha hs (hb y) (hb x) u) hl

theorem pairedCut_word_limit (q : Matrix (Fin d) (Fin d) ℂ)
    (i : RowIndex d) (u : ℝ) {f : ℕ → ℝ}
    (hb : ∀ n, f n ∈ Icc (0:ℝ) 1) (hf : Tendsto f atTop (𝓝 1)) (w : Word d) :
    Tendsto (fun n => pairedCut q i u (f n) (by rw [abs_of_nonneg (hb n).1]; exact (hb n).2) w)
      atTop (𝓝 (pairedCut q i u 1 (by simp) w)) := by
  let g (x : ℝ) := min 1 (max 0 x)
  have hg (x : ℝ) : |g x| ≤ 1 := by
    rw [abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
    exact min_le_left _ _
  let R := exteriorRectangle (row_height i) (i.2+1)
  have h := (continuous_cut_word (paired_shift R (Nat.succ_pos _) (row_height_lt i)
    (Nat.succ_pos _) u (by unfold g; fun_prop) hg) (R.pairCharge q) w).continuousAt.tendsto.comp hf
  have he (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : g x = x :=
    (congrArg (min 1) (max_eq_right hx.1)).trans (min_eq_right hx.2)
  simpa only [Function.comp_def,he 1 (by simp),he _ (hb _),pairedCut,R] using h

end Kpz.Profile.Cut
