module

public import Kpz.ThermalHierarchy.Boost
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Small values on shrinking chords

The mean value theorem, used in the outer thirds of an interval, bounds
some value of the nth derivative by a constant times the oscillation
divided by the nth power of the length. Consequently a family of chords
with values O(t^(n+1)) has vanishing nth derivative on its limiting line.
-/

@[expose] public section
noncomputable section

open Filter Topology Set
open scoped ContDiff

namespace Kpz.ThermalHierarchy

private def cost : ℕ → ℝ
  | 0 => 1
  | n+1 => cost n * 6 * 3^n

private lemma cost_pos (n : ℕ) : 0 < cost n := by
  induction n with
  | zero => simp [cost]
  | succ n ih => rw [cost]; positivity

private theorem intermediate_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ)
    {a b B : ℝ} (hab : a < b) (hb : ∀ x ∈ Icc a b, |f x| ≤ B) :
    ∃ y ∈ Icc a b, |iteratedDeriv n f y| * (b-a)^n ≤ cost n * B := by
  induction n generalizing a b with
  | zero => exact ⟨a,left_mem_Icc.mpr hab.le,by simpa [cost] using hb a (left_mem_Icc.mpr hab.le)⟩
  | succ n ih =>
    obtain ⟨x,hx,h1⟩ := ih (a := a) (b := a + (b-a)/3) (by linarith)
      (fun y hy => hb y ⟨hy.1,by linarith [hy.2]⟩)
    obtain ⟨z,hz,h2⟩ := ih (a := b - (b-a)/3) (b := b) (by linarith)
      (fun y hy => hb y ⟨by linarith [hy.1],hy.2⟩)
    have hxz : x < z := by linarith [hx.2,hz.1]
    have hd := hf.differentiable_iteratedDeriv n (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))
    obtain ⟨y,hy,he⟩ := exists_deriv_eq_slope _ hxz hd.continuous.continuousOn hd.differentiableOn
    refine ⟨y,⟨hx.1.trans hy.1.le,hy.2.le.trans hz.2⟩,?_⟩
    rw [iteratedDeriv_succ,he,abs_div,abs_of_pos (sub_pos.mpr hxz)]
    rw [add_sub_cancel_left] at h1
    rw [sub_sub_cancel] at h2
    have hp := pow_nonneg (show 0 ≤ (b-a)/3 by linarith) n
    have hu := mul_le_mul_of_nonneg_right (abs_sub (iteratedDeriv n f z)
      (iteratedDeriv n f x)) hp
    rw [pow_succ,show (b-a)^n = ((b-a)/3)^n * 3^n by rw [← mul_pow]; ring_nf]
    rw [cost]
    calc
      _ ≤ |iteratedDeriv n f z - iteratedDeriv n f x| / (z-x) *
          (((b-a)/3)^n * 3^n * (3*(z-x))) := by
        gcongr
        linarith [hx.2,hz.1]
      _ = |iteratedDeriv n f z - iteratedDeriv n f x| * ((b-a)/3)^n * (3 * 3^n) := by
        have := sub_pos.mpr hxz
        field_simp
      _ ≤ (cost n * B + cost n * B) * (3 * 3^n) :=
        mul_le_mul_of_nonneg_right (hu.trans (by rw [add_mul]; linarith)) (by positivity)
      _ = _ := by ring

theorem smooth_partial {F : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ F) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => iteratedDeriv n (fun s => F (p.1,s)) p.2) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    let G (p : ℝ × ℝ) := iteratedDeriv n (fun s => F (p.1,s)) p.2
    have eq : (fun p : ℝ × ℝ => iteratedDeriv (n+1) (fun s => F (p.1,s)) p.2) =
        fun p => fderiv ℝ G p (0,1) := by
      funext p
      have hp : HasDerivAt (fun s => (p.1,s)) (0,1) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' _)
      have hd := ((ih.differentiable (by simp)) p).hasFDerivAt
      rw [iteratedDeriv_succ]
      exact (hd.comp_hasDerivAt _ hp).deriv
    rw [eq]
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

theorem chord_deriv {F : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ F) {n : ℕ} {B : ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ s ∈ Icc 0 t, |F (t,s)| ≤ B*t^(n+1)) :
    iteratedDeriv n (fun s => F (0,s)) 0 = 0 := by
  let G (p : ℝ × ℝ) := |iteratedDeriv n (fun s => F (p.1,s)) p.2|
  suffices G (0,0) = 0 from abs_eq_zero.mp this
  by_contra hne
  have hp : 0 < G (0,0) := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
  let δ := G (0,0)/2
  have hd : 0 < δ := half_pos hp
  have hc : Continuous G := (smooth_partial hf n).continuous.abs
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp
    (hc.continuousAt (lt_mem_nhds (show δ < G (0,0) from half_lt_self hp)))
  have hh : Tendsto (fun t : ℝ => cost n * B * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0:ℝ)) (tendsto_id (x := 𝓝 (0:ℝ)))).const_mul (cost n * B)
  have ha : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hb : ∀ᶠ t : ℝ in 𝓝[>] 0, t < ε := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)
  obtain ⟨t,ht,htpos,hv,hw⟩ := (h.and (ha.and (hb.and (hh.eventually (gt_mem_nhds hd))))).exists
  obtain ⟨s,hs,hj⟩ := intermediate_deriv (hf.comp₂ (contDiff_const (c := t)) contDiff_id)
    n htpos ht
  have he : δ < G (t,s) := by
    apply hball
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,
      abs_of_pos htpos,abs_of_nonneg hs.1,max_eq_left hs.2]
    exact hv
  rw [sub_zero,pow_succ] at hj
  have ht' : G (t,s) ≤ cost n * B * t := by
    apply (mul_le_mul_iff_left₀ (pow_pos htpos n)).mp
    exact hj.trans_eq (by ring)
  exact (he.trans_le ht').not_ge (show cost n * B * t < δ from hw).le

/-- If all these chords have the same limiting line, analyticity on
that one line forces it to vanish identically. -/
theorem chord_flat {f : ℝ → ℝ} (ha : AnalyticOnNhd ℝ f univ)
    (h : ∀ n : ℕ, ∃ (F : ℝ × ℝ → ℝ) (B : ℝ), ContDiff ℝ ∞ F ∧
      (∀ s, F (0,s) = f s) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ s ∈ Icc 0 t, |F (t,s)| ≤ B*t^(n+1)) :
    f = fun _ => 0 := by
  apply ha.eq_of_eventuallyEq analyticOnNhd_const (z₀ := 0)
  apply analyticOrderAt_eq_top.mp
  rw [ENat.eq_top_iff_forall_ge]
  intro n
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha 0 (mem_univ _))]
  intro i _
  obtain ⟨F,B,hf,he,ht⟩ := h i
  rw [← show (fun s => F (0,s)) = f from funext he]
  exact chord_deriv hf ht

end Kpz.ThermalHierarchy
