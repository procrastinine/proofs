import Kpz.WeakField.CellTest

/-!
# A uniform nonzero overlap in a weak field

The curvature of the pressure along the successor flow is strictly
positive. Combining the zero-field formula with uniform control of
the slope gives a linear lower bound on the current overlap. The
slope itself gives the bound for the product of the two tests.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows
open Kpz.ThermalState Kpz.ThermalHierarchy Kpz.Yangian.Periodic Kpz.Setting
open Kpz.Yangian hiding centered
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.WeakField

private lemma linear_bound {f : ℝ → ℝ} {a δ : ℝ} (hf : Differentiable ℝ f)
    (h₀ : f 0 = 0) (hd : ∀ u : ℝ, |u| ≤ δ → a ≤ -deriv f u)
    {s : ℝ} (hs : |s| ≤ δ) : a * |s| ≤ |f s| := by
  have h (x y : ℝ) (hx : -δ ≤ x) (hy : y ≤ δ) (he : x < y) :
      a * (y-x) ≤ f x - f y := by
    obtain ⟨u,hu,ht⟩ := exists_hasDerivAt_eq_slope f (deriv f) he hf.continuous.continuousOn
      (fun z _ => (hf z).hasDerivAt)
    have hu' := hd u (abs_le.mpr ⟨hx.trans hu.1.le,hu.2.le.trans hy⟩)
    rw [ht,← neg_div,le_div_iff₀ (sub_pos.mpr he),neg_sub] at hu'
    exact hu'
  have hδ := (abs_nonneg _).trans hs
  rcases lt_trichotomy s 0 with h₁|h₁|h₁
  · have ht := h s 0 (abs_le.mp hs).1 hδ h₁
    rw [h₀,sub_zero,zero_sub] at ht
    rw [abs_of_neg h₁]
    exact ht.trans (le_abs_self _)
  · simp [h₁,h₀]
  have ht := h 0 s (neg_nonpos.mpr hδ) (abs_le.mp hs).2 h₁
  rw [h₀,zero_sub,sub_zero] at ht
  rw [abs_of_pos h₁]
  exact ht.trans (neg_le_abs _)

open Kpz.Yangian.Cells

variable {N d m n : ℕ} [NeZero d] [NeZero m] [NeZero n] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)

variable {ι : Type*} {K a : ℝ} {b : ι → ℝ} {f : ι → Flows}
    (hw : ∀ i, width (f i) + 1 ≤ m)

/-- Lower bounds for the two overlaps, uniform in the flow and its temperature. -/
theorem lower_slope (p : ι → Fin N → ℝ) (hp : ∀ i, V.act (p i) ≠ 0) (hK : 1 ≤ K)
    (hb : ∀ i, Q.CellBounds (hw i) (p i) (b i) K)
    (ha : 0 < a)
    (ha' : ∀ i, 3*a ≤ G.Cadj/2 * hess (Q.moment (p i))
      (b i • f i) (shift (f i)) (shift (f i))) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ᶠ n : ℕ in atTop, ∀ i, ∀ s : ℝ, |s| ≤ δ →
      let E := experiment Q (hw i) (p i) (b i)
      a * |s| ≤ |E.overlap m n s| ∧ a ≤ -deriv (E.overlap m n) s := by
  obtain ⟨δ,hδ,hd,hh⟩ := Experiment.uniform_slope (d^m) m (zero_le_one.trans hK) ha
  have hu := Metric.tendstoUniformlyOn_iff.mp (Q.slope_uniform_family hw p hp hK hb) a ha
  refine ⟨δ,hδ,hd,?_⟩
  filter_upwards [hh,hu,eventually_ge_atTop 4] with n h₁ h₂ hn i s hs
  let _ : NeZero n := ⟨by omega⟩
  let E := experiment Q (hw i) (p i) (b i)
  have h₃ := h₂ i (Set.mem_univ _)
  rw [← slope_exchange Q (hw i) (p i) (b i) hn,Real.dist_eq] at h₃
  have hl (t : ℝ) (ht : |t| ≤ δ) : a ≤ -deriv (E.overlap m n) t := by
    have h := h₁ E (bounded Q (hw i) (p i) (b i) (hb i)) t ht
    unfold E at h ⊢
    linarith only [(abs_le.mp h).2,ha' i,(abs_lt.mp h₃).2]
  exact ⟨linear_bound (fun x => (E.slope hn m x).differentiableAt)
    (overlap_zero Q (hw i) (p i) (b i) hn) hl hs,hl s hs⟩

end Kpz.WeakField
