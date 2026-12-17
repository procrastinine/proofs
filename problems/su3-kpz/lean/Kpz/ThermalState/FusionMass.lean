import Kpz.ThermalState.FusionPositive

/-!
# An inequality for the rapidity integrals of the curvature
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


lemma integral_extend {g : ℝ → ℝ} (hg : Integrable g) :
    (∫ x, Jet.extend g x) = (∫ x, g x)/2 := by
  have hh (x : ℝ) : Jet.extend (fun _ => 1) x = 1/2 := by
    simp only [Jet.extend,mul_one,Jet.shifted_integral]
  have he := Jet.pairing hg (f:=fun _ => 1) (A:=1)
    measurable_const (fun _ => by simp)
  simp only [hh,mul_one,integral_mul_const] at he
  rw [← he]; ring

variable {F : Family d} {p b : Field d} {g : ℝ → ℝ}

lemma integral_edge_lower (h : OnStrip F) (i : RowIndex d)
    (hi : Integrable (realPart F i)) (hg : Integrable g)
    (he : ∀ y, g y ≤ edgeValue F i y) :
    (∫ x, g x) ≤ 2 * ∫ x, realPart F i x := by
  have hm (x : ℝ) : Jet.extend g x ≤ realPart F i x := by
    have ht : Integrable (fun y => Jet.strip (x-y) * g y) :=
      hg.bdd_mul (Jet.strip_measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
        (.of_forall (fun y => by rw [Real.norm_eq_abs]; exact Jet.Cauchy.strip_le_one _))
    rw [h.extend i]
    exact integral_mono ht (h.edge_integrable i x) fun y =>
      mul_le_mul_of_nonneg_left (he y) (Jet.strip_pos _).le
  have hh := integral_mono (Jet.extend_integrable hg) hi hm
  rw [integral_extend hg] at hh
  linarith

def mass (w : Field d) (i : RowIndex d) : ℝ := ∫ u, w i u

lemma mass_positive (h : OnStrip F) (i : RowIndex d)
    (hi : Integrable (realPart F i)) (hp : ∀ u, 0 < realPart F i u) :
    0 < mass (realPart F) i :=
  integral_pos_of_integrable_nonneg_ne_zero (h.continuous _) hi
    (fun u => (hp u).le) (hp 0).ne'

lemma mass_lower (h : OnStrip F) (hi : ∀ i, Integrable (realPart F i))
    (he : edgeValue F = driver p (realPart F) b)
    (hw : ∀ i u, 0 ≤ realPart F i u)
    (hb : ∀ i u, 0 ≤ b i u)
    (i : RowIndex d) {l r : ℝ} (hp : ∀ u, l ≤ p i u ∧ p i u ≤ r) :
    (1-r) * (∑ j ∈ H i, mass (realPart F) j) +
      l * (∑ j ∈ V i, mass (realPart F) j) ≤ 2 * mass (realPart F) i := by
  have hh : Integrable (horizontal (realPart F) i) :=
    integrable_finsetSum _ (fun j _ => hi j)
  have hv : Integrable (vertical (realPart F) i) :=
    integrable_finsetSum _ (fun j _ => hi j)
  have hc := (hh.const_mul (1-r)).add (hv.const_mul l)
  have hx (u : ℝ) : (1-r)*horizontal (realPart F) i u + l*vertical (realPart F) i u ≤
      edgeValue F i u := by
    have hH : 0 ≤ horizontal (realPart F) i u := Finset.sum_nonneg fun j _ => hw j u
    have hV : 0 ≤ vertical (realPart F) i u := Finset.sum_nonneg fun j _ => hw j u
    rw [he,driver]
    exact (add_le_add (mul_le_mul_of_nonneg_right (sub_le_sub_left (hp u).2 1) hH)
      (mul_le_mul_of_nonneg_right (hp u).1 hV)).trans (le_add_of_nonneg_right (hb i u))
  have hs := integral_edge_lower h i (hi i) hc hx
  simp only [Pi.add_apply] at hs
  rw [integral_add (hh.const_mul _) (hv.const_mul _),integral_const_mul,integral_const_mul]
    at hs
  unfold horizontal vertical at hs
  rw [integral_finsetSum _ (fun j _ => hi j),integral_finsetSum _ (fun j _ => hi j)] at hs
  exact hs

end Kpz.ThermalState.Fusion
