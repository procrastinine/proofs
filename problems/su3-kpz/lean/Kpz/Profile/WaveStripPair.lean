module

public import Kpz.Profile.WaveStripMeasurable
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Products of two continued multipliers

A kernel of transition amplitudes is determined by its real values.
To continue a product between two test vectors we put one row on
each vector. The adjoint row uses the transposed Gram kernel, and
the complex conjugate in the first slot of the Hilbert pairing is
compensated by reflecting its argument in the real axis.
-/
@[expose] public section
noncomputable section
open Complex Filter MeasureTheory Set Metric
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.Profile.Cut

namespace StripKernel

variable {f g : ℝ → ℝ → ℂ}

def transpose (A : StripKernel f) (he : ∀ u v, f v u = g u v) : StripKernel g where
  K z w := A.K w z
  real u v := (A.real v u).trans (he u v)
  left := A.right
  right := A.left
  continuous := A.continuous.comp continuous_swap.continuousOn (fun _ h => ⟨h.2,h.1⟩)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {v w : ℂ → H}

def adjoint [CompleteSpace H] {T : ℝ → H →L[ℂ] H} {x : H}
    (A : StripKernel (fun u v => ⟪T u x,T v x⟫_ℂ))
    (h : ∀ u v, Commute (T u) (T v).adjoint) :
    StripKernel (fun u v => ⟪(T u).adjoint x,(T v).adjoint x⟫_ℂ) := by
  refine A.transpose fun u v => ?_
  calc
    ⟪T v x,T u x⟫_ℂ = ⟪x,(T v).adjoint (T u x)⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
    _ = ⟪x,T u ((T v).adjoint x)⟫_ℂ :=
      congrArg (fun U : H →L[ℂ] H => ⟪x,U x⟫_ℂ) (h u v).eq.symm
    _ = _ := (ContinuousLinearMap.adjoint_inner_left _ _ _).symm

lemma inner_analytic (a : H) (hv : AnalyticOnNhd ℂ v strip) :
    AnalyticOnNhd ℂ (fun z => ⟪a,v z⟫_ℂ) strip := by
  apply DifferentiableOn.analyticOnNhd _ strip_open
  exact (innerSL ℂ a).differentiable.comp_differentiableOn hv.differentiableOn

lemma reflected_inner_analytic (a : H) (hv : AnalyticOnNhd ℂ v strip) :
    AnalyticOnNhd ℂ (fun z => ⟪v (conj z),a⟫_ℂ) strip := by
  simpa only [inner_conj_symm] using strip_analytic_conj (inner_analytic a hv)

theorem pair (A : StripKernel f)
    (hv : AnalyticOnNhd ℂ v strip) (hw : AnalyticOnNhd ℂ w strip)
    (he : ∀ u t : ℝ, f u t = ⟪w t,v u⟫_ℂ) :
    ∀ z ∈ strip, ∀ y ∈ strip, A.K z y = ⟪w (conj y),v z⟫_ℂ := by
  intro z hz
  have h (t : ℝ) : A.K z t = ⟪w t,v z⟫_ℂ :=
    rational_identity ((A.left _ (strip_real t)).analyticOnNhd strip_open)
      (inner_analytic _ hv) strip_open strip_preconnected (strip_real 0)
      (fun r _ => (A.real r t).trans (he r t)) hz
  have ht := rational_identity ((A.right _ hz).analyticOnNhd strip_open)
    (reflected_inner_analytic _ hw) strip_open strip_preconnected (strip_real 0)
    (fun r _ => by rw [conj_ofReal]; exact h r)
  exact fun _ hy => ht hy

end StripKernel



variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {v : ℝ → Lp ℂ 2 μ}

theorem AnalyticVersion.adjoint_path (V : AnalyticVersion v strip)
    {F : X → ℂ → ℂ} {b : X → ℂ} (ha : ∀ x, AnalyticOnNhd ℂ (F x) strip)
    (he : ∀ r : ℚ, ∀ᵐ x ∂μ, v r x = conj (F x r) * b x) :
    ∀ᵐ x ∂μ, ∀ z ∈ strip, V.path (z,x) = conj (F x (conj z)) * b x := by
  filter_upwards [V.analytic_path,ae_all_iff.mpr he,
    ae_all_iff.mpr fun r : ℚ => V.version _ (strip_real r)] with x hx hr hv
  have h := rational_identity hx
    ((strip_analytic_conj (ha x)).mul (analyticOnNhd_const (v := b x)))
    strip_open strip_preconnected (strip_real 0) (fun r _ => ?_)
  · exact fun _ hz => h hz
  rw [← hv r,V.real _ (strip_real _),conj_ofReal]
  exact hr r

theorem AnalyticVersion.pair_inner {u : ℝ → Lp ℂ 2 μ}
    (U : AnalyticVersion u strip) (V : AnalyticVersion v strip)
    {z : ℂ} (hz : z ∈ strip) (B Y : Lp ℂ 2 μ)
    (ha : ∀ x, AnalyticOnNhd ℂ (fun z => U.path (z,x)) strip)
    (he : ∀ r : ℚ, ∀ᵐ x ∂μ, v r x = conj (U.path ((r:ℝ),x)) * B x)
    (hy : ∀ᵐ x ∂μ, Y x = U.path (z,x) * U.path (conj z,x)) :
    ⟪V.value z,U.value z⟫_ℂ = ⟪B,Y⟫_ℂ := by
  have h := V.adjoint_path (F := fun x z => U.path (z,x)) ha he
  rw [L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [U.version _ hz,V.version _ hz,h,hy] with x hx hx' hx'' hy'
  rw [hx,hx',hx'' _ hz,hy',RCLike.inner_apply,RCLike.inner_apply,map_mul,
    starRingEnd_self_apply]
  ring

end Kpz.Profile.Cut
