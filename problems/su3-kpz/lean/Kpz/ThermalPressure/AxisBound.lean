import Kpz.ThermalPressure.GreenExpansion

/-!
# Extending large-rapidity bounds to the whole real axis
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open Metric

variable {F G : Family d} {p q : ℕ}

/-- Only neighbourhoods of the real axis are needed, allowing poles
at the two edges of the strip. -/
def SmoothAxis (F : Family d) : Prop :=
  ∀ i (u : ℝ), AnalyticAt ℂ (F i) u

def AxisBound (p q : ℕ) (F : Family d) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i (u : ℝ), ‖F i u‖ ≤ C * width i ^ p / scale i u ^ q

lemma SmoothAxis.side (h : SmoothAxis F) (i : RowIndex d) :
    Continuous (fun x : ℝ => F i x) :=
  continuous_iff_continuousAt.mpr fun x =>
    (h i x).continuousAt.comp Complex.continuous_ofReal.continuousAt

lemma SmoothAxis.jet (h : SmoothAxis F) (j : ℕ) : SmoothAxis (species F j) := by
  intro i u
  induction j with
  | zero => simpa [species] using h i u
  | succ j ih =>
    rw [species,iteratedDeriv_succ]
    exact ih.deriv

lemma SmoothAxis.forward (h : SmoothAxis F) : SmoothAxis (ThermalPressure.forward F) :=
  fun i u => (h (i.1,i.2+1) u).fun_sub (h i u)

lemma SmoothAxis.smul (h : SmoothAxis F) (c : ℂ) : SmoothAxis (c • F) :=
  fun i u => show AnalyticAt ℂ (c • F i) u from (h i u).const_smul

lemma SmoothAxis.sub (h : SmoothAxis F) (g : SmoothAxis G) : SmoothAxis (F-G) :=
  fun i u => (h i u).sub (g i u)

lemma SmoothAxis.charge (h : SmoothAxis F) (g : SmoothAxis G) :
    SmoothAxis (ThermalPressure.charge F G) := by
  intro i u
  exact ((Finset.analyticAt_fun_sum (V i) fun j _ => h j u).sub
    (Finset.analyticAt_fun_sum (H i) fun j _ => h j u)).add (g i u)

lemma SmoothAxis.compact (h : SmoothAxis F) (q : ℕ) (R : ℝ) :
    ∃ C : ℝ, ∀ i (u : ℝ), scale i u < R → ‖F i u‖ * scale i u ^ q ≤ C := by
  obtain ⟨L,hL⟩ := exists_nat_gt R
  let B := Jet.Plane d × Fin L
  have hc (b : B) : ∃ C : ℝ, ∀ u ∈ Set.Icc (-R) R,
      ‖F (b.1,b.2.val) u‖ * scale (b.1,b.2.val) u ^ q ≤ C := by
    have he : Continuous fun u : ℝ => scale (b.1,b.2.val) u := by
      simp only [scale,Complex.ofReal_re]
      fun_prop
    exact isCompact_Icc.exists_bound_of_continuousOn
      ((h.side (b.1,b.2.val)).norm.mul (he.pow q)).continuousOn |>.imp fun C hh u hu =>
        (le_abs_self _).trans (by rw [← Real.norm_eq_abs];exact hh u hu)
  choose C hC using hc
  obtain ⟨D,hD⟩ := (Set.finite_range C).bddAbove
  refine ⟨D,fun ⟨a,n⟩ u hu => ?_⟩
  simp only [scale,width,Complex.ofReal_re] at hu
  have hn : n < L := by exact_mod_cast (show (n:ℝ) < L by linarith [abs_nonneg u])
  let b : B := (a,⟨n,hn⟩)
  have hr := Nat.cast_nonneg (α:=ℝ) n
  exact (hC b u ⟨by linarith [neg_le_abs u],by linarith [le_abs_self u]⟩).trans
    (hD (Set.mem_range_self b))

lemma Growth.axis (h : Growth p q F) (g : SmoothAxis G)
    (he : AtAxis fun i u => F i u = G i u) : AxisBound p q G := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨R,_,hR⟩ := Remote.and h he
  obtain ⟨D,hD⟩ := g.compact q R
  refine ⟨max C D,hC.trans (le_max_left _ _),fun i u => ?_⟩
  have hs := zero_lt_one.trans_le (scale_one i u)
  have hw := width_pos i
  by_cases hr : R ≤ scale i u
  · obtain ⟨hy,hz⟩ := hR i u (by simpa using hr)
    rw [← hz u rfl]
    exact hy.trans (by gcongr;exact le_max_left _ _)
  rw [le_div_iff₀ (by positivity)]
  exact (hD i u (lt_of_not_ge hr)).trans
    ((le_max_right C D).trans (le_mul_of_one_le_right (le_max_of_le_left hC)
      (one_le_pow₀ (width_one _))))


end Kpz.ThermalPressure
