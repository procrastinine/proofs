import Kpz.ThermalDefect.Slide
import Kpz.Profile.JetStrip

/-!
# Continuation of a train identity from the real axis

This is a finite-volume continuation. In particular, no estimate on
the norm of a sweep at complex rapidity is needed.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α]
    {η θ : Bond d} {R X Y : Term α d}


open Kpz.Profile.Cut.Jet

theorem along_connected {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Set ℂ} (hs : IsPreconnected S) (h0 : ((0:ℝ):ℂ) ∈ S)
    {f g : ℂ → E} (hf : AnalyticOnNhd ℂ f S)
    (hg : AnalyticOnNhd ℂ g S) (he : ∀ u : ℝ, f u = g u) {z : ℂ} (hz : z ∈ S) :
    f z = g z := by
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (U := S) hf hg hs h0 ?_ hz
  rw [frequently_nhdsWithin_iff, frequently_iff]
  intro T ht
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp ht
  have hm : ((δ/2:ℝ):ℂ) ∈ Metric.ball ((0:ℝ):ℂ) δ := by
    rw [Metric.mem_ball,Complex.ofReal_zero,dist_zero_right,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  exact ⟨_,hb hm,he _,fun hx => (half_pos hδ).ne' (Complex.ofReal_injective hx)⟩

theorem along_strip {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} (hf : ∀ z, Strip.inside z → AnalyticAt ℂ f z)
    (hg : ∀ z, Strip.inside z → AnalyticAt ℂ g z)
    (he : ∀ u : ℝ, f u = g u) {z : ℂ} (hz : Strip.inside z) : f z = g z := by
  let S := {w : ℂ | Strip.inside w}
  have eq : S = Complex.imLm ⁻¹' Set.Icc (-(1/2:ℝ)) (1/2) := by
    ext w
    change |w.im| ≤ (1/2:ℝ) ↔ -(1/2:ℝ) ≤ w.im ∧ w.im ≤ 1/2
    exact abs_le
  have hs : IsPreconnected S := by
    rw [eq]
    exact ((convex_Icc (𝕜:=ℝ) (-(1/2:ℝ)) (1/2)).linear_preimage Complex.imLm).isPreconnected
  have h0 : ((0:ℝ):ℂ) ∈ S := by simp [S, Strip.inside]
  exact along_connected hs h0 hf hg he hz

variable {U A B : ℂ → Term α d} {z : ℂ}

omit [NeZero d] in
lemma analytic_vertex {n : ℕ} (i : Fin n) (h : AnalyticAt ℂ A z) :
    AnalyticAt ℂ (fun w => thA i (A w)) z :=
  ((thA (α:=α) (d:=d) i).toLinearMap.toContinuousLinearMap.analyticAt _).comp h

omit [NeZero d] in
lemma analytic_sweep (h : AnalyticAt ℂ U z) (n : ℕ) :
    AnalyticAt ℂ (fun w => sweep (U w) n) z := by
  unfold sweep
  induction lI n with
  | nil => exact analyticAt_const
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (analytic_vertex i h).mul ih

omit [NeZero d] in
lemma analytic_inverse (h : AnalyticAt ℂ U z) (hu : IsUnit (U z)) :
    AnalyticAt ℂ (fun w => Ring.inverse (U w)) z :=
  (analyticAt_inverse (𝕜:=ℂ) hu.unit).comp (f:=U) h

structure Holomorphic (U : ℂ → Term α d) : Prop where
  analytic : ∀ z, Strip.inside z → AnalyticAt ℂ U z
  unit : ∀ z, Strip.inside z → IsUnit (U z)

theorem Through.continue (hu : Holomorphic U)
    (ha : ∀ w, Strip.inside w → AnalyticAt ℂ A w)
    (hr : ∀ x : ℝ, Through η (U x) (A x)) (hz : Strip.inside z) :
    Through η (U z) (A z) := by
  refine ⟨hu.unit z hz, fun n => ?_⟩
  unfold SemiconjBy
  apply along_strip (f:=fun w => sweep (U w) (n+1) * inserted η (A w) n)
    (g:=fun w => outgoing η (exitTerm (U w) (A w)) n * sweep (U w) (n+1)) _ _
    (fun x => ((hr x).interval n).eq) hz
  · intro w hw
    exact (analytic_sweep (hu.analytic w hw) _).mul
      (analyticAt_const.add (analytic_vertex _ (ha w hw)))
  · intro w hw
    have u := hu.analytic w hw
    have he := (u.mul (ha w hw)).mul (analytic_inverse u (hu.unit w hw))
    exact (analyticAt_const.add (analytic_vertex _ he)).mul (analytic_sweep u _)

end Kpz.ThermalDefect
