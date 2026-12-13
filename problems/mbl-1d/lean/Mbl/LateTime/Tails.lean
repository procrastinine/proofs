module

public import Mbl.LateTime.Concentration
public import Mbl.LateTime.Density
public import Mbl.LateTime.DifferenceGradient

/-!
# Exceptional times for smooth phase measurements

A uniform bound on the squared gradient gives a Gaussian upper tail
for the upper density of times. A lower tail follows by negating the
measurement. The center of the bound need only control the means
over the translates of one group of phase differences.
-/

@[expose] public section
noncomputable section

open MeasureTheory UnitAddTorus Finset

namespace Mbl.LateTime

open Nonresonance

variable {ι κ : Type*} [Fintype ι] {s : ι → κ} {E : ι → ℝ}
    {f : UnitAddTorus ι → ℝ} {g : UnitAddTorus ι → ι → ℝ} {D m r : ℝ}

namespace PhaseGradient

private def tilt (D m r t : ℝ) := Real.exp ((4*r/D) * (t-m-r))

private lemma tilt_continuous : Continuous (tilt D m r) :=
  (continuous_const.mul ((continuous_id.sub continuous_const).sub continuous_const)).rexp

private lemma tilt_ge (hD : 0 < D) (hr : 0 < r) {t : ℝ} (ht : m+r ≤ t) :
    1 ≤ tilt D m r t := Real.one_le_exp_iff.mpr
  (mul_nonneg (by positivity) (by linarith))

private lemma tilt_average (h : PhaseGradient f g) (hD : 0 < D)
    (hg : ∀ x, ∑ i, g x i ^ 2 ≤ D) (hm : (∫ x, f x ∂haar ι) ≤ m) (hr : 0 < r) :
    (∫ x, tilt D m r (f x) ∂haar ι) ≤ Real.exp (-(2 * r^2 / D)) := by
  let a := 4*r/D
  let b := ∫ x, f x ∂haar ι
  have ha : 0 < a := by unfold a; positivity
  have he (x) : tilt D m r (f x) = Real.exp (a * (b-m-r)) * Real.exp (a * (f x - b)) := by
    rw [← Real.exp_add]
    unfold tilt a
    congr 1
    ring
  simp_rw [he, integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (h.centered_exp hg a) (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Real.exp_le_exp]
  have hopt : a * (-r) + a^2 * D / 8 = -(2 * r^2 / D) := by
    unfold a
    field_simp
    ring
  rw [← hopt]
  exact add_le_add (mul_le_mul_of_nonneg_left (by change b ≤ m at hm; linarith) ha.le) le_rfl

theorem haar_upper_tail (h : PhaseGradient f g) (hD : 0 < D)
    (hg : ∀ x, ∑ i, g x i ^ 2 ≤ D) (hm : (∫ x, f x ∂haar ι) ≤ m) (hr : 0 < r) :
    (haar ι).real {x | m+r ≤ f x} ≤ Real.exp (-(2 * r^2 / D)) := by
  have hc : Continuous (fun x => tilt D m r (f x)) := tilt_continuous.comp h.continuous
  have hh := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le)
    (compact_integrable (μ := haar ι) hc) 1
  rw [one_mul] at hh
  exact ((measureReal_mono (show {x | m+r ≤ f x} ⊆ {x | 1 ≤ tilt D m r (f x)} from
    fun _ hx => tilt_ge hD hr hx)).trans hh).trans (h.tilt_average hD hg hm hr)

theorem coset_upper_tail (h : PhaseGradient f g) (hD : 0 < D)
    (hg : ∀ x, ∑ i, g x i ^ 2 ≤ D)
    (he : TraceRelations s E) {p : Equiv.Perm ι} (hp : ∀ i, s (p i) = s i)
    (hm : ∀ x, cosetMean p f x ≤ m) (hr : 0 < r) :
    upperDensity {t | m+r ≤ f (phases E t)} ≤ Real.exp (-(r^2 / (2*D))) := by
  have hc : Continuous (fun x => tilt (4*D) m r (f x)) := tilt_continuous.comp h.continuous
  have hh := coset_invariant E p he hp hc
  refine density_markov (hc.comp (phases_continuous E))
    (fun _ => (Real.exp_pos _).le) (fun _ ht => tilt_ge (by positivity) hr ht) hh ?_
  intro t
  rw [show r^2 / (2*D) = 2 * r^2 / (4*D) by field_simp; ring]
  exact (difference p h (phases E t)).tilt_average (by positivity)
    (difference_bound p hg (phases E t)) (hm _) hr

theorem neg (h : PhaseGradient f g) :
    PhaseGradient (fun x => -f x) (fun x i => -g x i) := by
  simpa only [neg_one_mul] using! h.scaled (-1)

theorem coset_lower_tail (h : PhaseGradient f g) (hD : 0 < D)
    (hg : ∀ x, ∑ i, g x i ^ 2 ≤ D)
    (he : TraceRelations s E) {p : Equiv.Perm ι} (hp : ∀ i, s (p i) = s i)
    (hm : ∀ x, m ≤ cosetMean p f x) (hr : 0 < r) :
    upperDensity {t | f (phases E t) ≤ m-r} ≤ Real.exp (-(r^2 / (2*D))) := by
  have hneg (x) : cosetMean p (fun y => -f y) x ≤ -m := by
    rw [cosetMean, integral_neg]
    exact neg_le_neg (hm x)
  have ht := h.neg.coset_upper_tail hD (fun x => by simpa only [neg_sq] using hg x)
    he hp hneg hr
  exact (upperDensity_mono (show {t | f (phases E t) ≤ m-r} ⊆
    {t | -m+r ≤ -f (phases E t)} from fun t ht => by
      simp only [Set.mem_ofPred_eq] at *
      linarith)).trans ht

theorem coset_tail (h : PhaseGradient f g) (hD : 0 < D)
    (hg : ∀ x, ∑ i, g x i ^ 2 ≤ D)
    (he : TraceRelations s E) {p : Equiv.Perm ι} (hp : ∀ i, s (p i) = s i)
    (hm : ∀ x, cosetMean p f x = m) (hr : 0 < r) :
    upperDensity {t | r ≤ |f (phases E t) - m|} ≤ 2 * Real.exp (-(r^2 / (2*D))) := by
  have hs : {t | r ≤ |f (phases E t) - m|} ⊆
      {t | m+r ≤ f (phases E t)} ∪ {t | f (phases E t) ≤ m-r} := by
    intro t ht
    simp only [Set.mem_union, Set.mem_ofPred_eq, le_abs] at *
    rcases ht with ht | ht
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rw [two_mul]
  exact ((upperDensity_mono hs).trans (upperDensity_union _ _)).trans (add_le_add
    (h.coset_upper_tail hD hg he hp (fun x => (hm x).le) hr)
    (h.coset_lower_tail hD hg he hp (fun x => (hm x).ge) hr))

/-- Scalar-invariant measurements have the full product law. Passing
to a permutation of phase differences is then unnecessary. -/
theorem independent_upper_tail [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (h : PhaseGradient f g) (hD : 0 < D) (hg : ∀ x, ∑ i, g x i ^ 2 ≤ D)
    (he : IndependentDifferences s E) (hi : ShiftInvariant s f)
    (hm : (∫ x, f x ∂haar ι) ≤ m) (hr : 0 < r) :
    upperDensity {t | m+r ≤ f (phases E t)} ≤ Real.exp (-(2*r^2/D)) := by
  have hc : Continuous (fun x => tilt D m r (f x)) := tilt_continuous.comp h.continuous
  have hh := (independent_real_phases s E he hc
    (fun x u => congrArg (tilt D m r) (hi x u))).sub
    (HasMean.const (∫ x, tilt D m r (f x) ∂haar ι))
  rw [sub_self] at hh
  exact density_markov (hc.comp (phases_continuous E))
    (fun _ => (Real.exp_pos _).le) (fun _ ht => tilt_ge hD hr ht) hh
    (fun _ => h.tilt_average hD hg hm hr)

theorem independent_lower_tail [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (h : PhaseGradient f g) (hD : 0 < D) (hg : ∀ x, ∑ i, g x i ^ 2 ≤ D)
    (he : IndependentDifferences s E) (hi : ShiftInvariant s f)
    (hm : m ≤ ∫ x, f x ∂haar ι) (hr : 0 < r) :
    upperDensity {t | f (phases E t) ≤ m-r} ≤ Real.exp (-(2*r^2/D)) := by
  have ht := h.neg.independent_upper_tail hD (fun x => by simpa only [neg_sq] using hg x)
    he (fun x u => congrArg Neg.neg (hi x u))
    (show (∫ x, -f x ∂haar ι) ≤ -m by rw [integral_neg]; exact neg_le_neg hm) hr
  exact (upperDensity_mono (show {t | f (phases E t) ≤ m-r} ⊆
    {t | -m+r ≤ -f (phases E t)} from fun t ht => by
      simp only [Set.mem_ofPred_eq] at *
      linarith)).trans ht

theorem independent_tail [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (h : PhaseGradient f g) (hD : 0 < D) (hg : ∀ x, ∑ i, g x i ^ 2 ≤ D)
    (he : IndependentDifferences s E) (hi : ShiftInvariant s f)
    (hm : (∫ x, f x ∂haar ι) = m) (hr : 0 < r) :
    upperDensity {t | r ≤ |f (phases E t) - m|} ≤ 2 * Real.exp (-(2*r^2/D)) := by
  have hs : {t | r ≤ |f (phases E t) - m|} ⊆
      {t | m+r ≤ f (phases E t)} ∪ {t | f (phases E t) ≤ m-r} := by
    intro t ht
    simp only [Set.mem_union, Set.mem_ofPred_eq, le_abs] at *
    rcases ht with ht | ht
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rw [two_mul]
  exact ((upperDensity_mono hs).trans (upperDensity_union _ _)).trans (add_le_add
    (h.independent_upper_tail hD hg he hi hm.le hr)
    (h.independent_lower_tail hD hg he hi hm.ge hr))

end PhaseGradient

end Mbl.LateTime
