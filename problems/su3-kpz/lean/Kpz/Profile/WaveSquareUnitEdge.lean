import Kpz.Profile.WaveSquareJetCoefficients
import Kpz.Profile.WaveSquareJetMoments
import Kpz.Profile.WaveSquareIntervals

/-!
# Normalization of a fresh edge

The horizontal and vertical constructions have the same unit-duration
law. Dividing the argument of a newly inserted edge by the square root
of its duration recovers this law independently of the auxiliary square.
-/

noncomputable section

open MeasureTheory Matrix Set
open scoped Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square Square.Disk Square.Disk.Table

variable {n : ℕ} [NeZero n] {t r : ℝ}

lemma axis_ready (n : ℕ) [NeZero n] (ht : 0 ≤ t) :
    ∀ᵐ B ∂axisLaw n t, Ready B :=
  (ae_map_iff (edge_continuous false false).aemeasurable ready_closed.measurableSet).mpr
    ((Physical.square n ht).factored.mono fun _ hA => hA.ready _ _)

theorem axis_size (n : ℕ) [NeZero n] (ht : 0 ≤ t) (r : ℝ) :
    PolynomialMoments (axisLaw n t) (Table.size r) := by
  have h := Physical.square n ht
  exact PolynomialMoments.push (size_moments (h.local_bound fun _ => ht) false false r)
    (h.marginal (fun _ => ht) false false) (size_continuous r).aestronglyMeasurable

theorem axis_increment (n : ℕ) [NeZero n] : IncrementLaw (axisLaw n 1) := by
  have h := Physical.square n (t:=1) zero_le_one
  have hr := axis_ready n (t:=1) zero_le_one
  have hs := axis_size n (t:=1) zero_le_one 0
  have he := h.marginal (fun _ => zero_le_one) false false
  refine ⟨hr,hs,?_,?_,?_⟩
  · intro i j
    rw [← (jet_moments hr hs i j).transport he]
    change (∫ A, -AnalyticSample.slopeAt (Physical.component i j) 0 A ∂Physical.unitMeasure n) = _
    rw [integral_neg,Physical.slope_mean,neg_zero]
  · intro i j k l
    rw [← ((jet_moments hr hs i j).mul (jet_moments hr hs k l)).transport he]
    refine Eq.trans ?_ (Physical.slope_covariance i j k l)
    exact integral_congr_ae (.of_forall fun _ => neg_mul_neg _ _)
  intro i j
  rw [← (bend_moments hr hs false i j).transport he]
  have hb (A : Table n) : bend false (Table.edge false false A) i j =
      AnalyticSample.twice (Physical.component i j) A / 2 := by
    simp only [AnalyticSample.twice,show (2:ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_zero]
    rfl
  simp_rw [hb]
  rw [integral_div,Physical.mean_coeff]
  ring

lemma axis_scale (n : ℕ) [NeZero n] (r : ℝ) :
    MeasurePreserving (stretch r) (axisLaw n 1) (axisLaw n (r^2)) := by
  simpa only [mul_one] using axis_stretch n (t:=1) zero_le_one r

lemma axis_unscale (n : ℕ) [NeZero n] (hr : 0 < r) :
    MeasurePreserving (stretch r⁻¹) (axisLaw n (r^2)) (axisLaw n 1) := by
  simpa only [inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 hr.ne')] using
    axis_stretch n (t:=r^2) (sq_nonneg _) r⁻¹

omit [NeZero n] in
lemma restore (hr : 0 < r) (B : Edge n) : stretch r (stretch r⁻¹ B) = B := by
  apply edge_ext
  intro z
  rw [stretch_value,stretch_value,Complex.ofReal_inv,inv_mul_cancel_left₀
    (Complex.ofReal_ne_zero.mpr hr.ne')]

namespace Physical

variable {T : Bool → ℝ}

def fresh (e : Bool) (r : ℝ) (p : Coupling n) := stretch r⁻¹ (Table.edge e false p.2)

lemma fresh_independent (n : ℕ) [NeZero n] (ht : ∀ e, 0 ≤ T e) (e : Bool) (hr : 0 < r) :
    MeasurePreserving (fun p => (partialSquare e false p,fresh e r p))
      (intervalLaw n T e (r^2)) ((timed n T).prod (axisLaw n 1)) :=
  ((MeasurePreserving.id (timed n T)).prod (axis_unscale n hr)).comp
    (interval_independent n ht e (sq_nonneg r))

lemma fresh_preserving (n : ℕ) [NeZero n] (ht : ∀ e, 0 ≤ T e) (e : Bool) (hr : 0 < r) :
    MeasurePreserving (fresh e r) (intervalLaw n T e (r^2)) (axisLaw n 1) :=
  measurePreserving_snd.comp (fresh_independent n ht e hr)

end Physical

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
