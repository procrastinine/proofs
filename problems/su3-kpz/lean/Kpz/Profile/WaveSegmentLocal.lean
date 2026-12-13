import Kpz.Profile.WaveSegmentPulse
import Kpz.Profile.WaveSegmentAnnulus

/-!
# The four first variations of the two-point function
-/

noncomputable section

open MeasureTheory Filter Matrix Real
open scoped ENNReal Topology Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Square.Disk Square.Disk.Table Square.Resampling

namespace Replacement

variable {n : ℕ} {e : Bool} {A B : Table n} {w z : ℂ}


variable {C H I X Y Z : Edge n} {A₀ : Table n} {p : Span n} {M r L : ℝ}

variable {R : ℝ} {a b c : ℂ}

lemma linear_form (U V : Operator n) (X Y : Edge n) (r : ℝ)
    (hc : ‖c‖ < R) (hr : 1 < R) (hz : ‖z‖ = R) :
    Contour.subtraction c z * normalized (U * V * impulse X Y r z * V⁻¹) =
      (r:ℂ)*((1+c)*Contour.kernel c z * insertion U V X -
        (1+c)*Contour.kernel c z * insertion U V Y) := by
  rw [scale_impulse,Contour.evaluate hc hr hz]
  ring

lemma Small.coordinate [NeZero n] (h : Small e p C X A r L M) (g : Small e p H Y B r L M)
    (i : Small e p I Z A₀ r L M) (hL : 10^27 ≤ L) (hr : Real.exp (1/(100*L)) ≤ R)
    (hr' : R ≤ 100*L) (hc : ‖c‖ ≤ Real.exp (thickness L))
    {U U₀ : Operator n} (hU : ‖U-U₀‖ ≤ r*M^12) (hU₀ : ‖U₀‖ ≤ M^2) :
    let V := remainder e p I A₀
    ‖wrap e A B U c - wrap e A B U (-1)‖ ≤
      r * (‖lead c R U₀ V X‖ + ‖lead c R U₀ V Y‖) + r^2*M^23 := by
  intro V
  obtain ⟨hR,hc'⟩ := radius_usable hL hr hc
  rw [h.project g.toFits U hR hc']
  refine avg_estimate (h.density_int g.toFits hR hc' U)
    (i.pulse_int hc' U₀ X) (i.pulse_int hc' U₀ Y) (zero_lt_one.trans hR) h.coeff ?_
  intro z hz
  obtain ⟨hz',hs⟩ := bound_circle hL hr hr' hc hz
  have ht := h.density_error g i hU hU₀ hz' (hz.trans_le hr')
  erw [← linear_form U₀ (V z) X Y r hc' hR hz,← mul_sub,norm_mul]
  exact (mul_le_mul (hs.trans h.large) ht (norm_nonneg _) h.pos).trans_eq (by ring)

def point (e : Bool) (a b : ℂ) (o : Bool) := atEdge e (spectral 1 (if o then a else b))

def coefficient (e : Bool) (a b : ℂ) (R : ℝ) (A : Table n)
    (V : ℂ → Operator n) (X : Edge n) (o : Bool) :=
  lead (point e a b o) R (bridge e A A (point e a b true) (point e a b false)) V X

lemma Small.comparison_bound [NeZero n]
    (h : Small e p C X A r L M) (g : Small e p H Y B r L M)
    (i : Small e p I Z A₀ r L M) (hL : 10^27 ≤ L)
    (hr : Real.exp (1/(100*L)) ≤ R) (hr' : R ≤ 100*L)
    (ha : |a.im| ≤ thickness L) (hb : |b.im| ≤ thickness L) :
    let F := coefficient e a b R A₀ (remainder e p I A₀)
    ‖observe a b A - observe a b B‖ ≤
      r * (‖F X false‖ + ‖F Y false‖ + ‖F X true‖ + ‖F Y true‖) + r^2*(2*M^23) := by
  intro F
  obtain ⟨hu,hu'⟩ := spectral_inner hL ha e
  obtain ⟨hv,hv'⟩ := spectral_inner hL hb e
  have hb₁ := h.bridge_diff g i hu hu' hv hv'
  have hb₂ := i.bridge_norm i hu hv
  let U := bridge e A B (point e a b true) (point e a b false)
  have hf (o : Bool) :
      ‖wrap e A B U (point e a b o)-wrap e A B U (-1)‖ ≤
        r*(‖F X o‖+‖F Y o‖)+r^2*M^23 := by
    have hc : ‖point e a b o‖ ≤ Real.exp (thickness L) := by
      cases o
      · exact spectral_small hL hb e
      exact spectral_small hL ha e
    exact h.coordinate g i hL hr hr' hc hb₁ hb₂
  rw [h.comparison g.toFits]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (wrap e A B U (-1)) _).trans
  rw [norm_sub_rev (wrap e A B U (-1))]
  exact (add_le_add (hf false) (hf true)).trans_eq (by ring)

end Replacement

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical
