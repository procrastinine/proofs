module

public import Kpz.Profile.WaveSchurHalfLine
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Differentiating a bounded operator on a Hilbert basis
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology
open ContinuousLinearMap
open scoped lp InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Schur.HalfLine



variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma constant {f : ℝ → V} (hd : ∀ t, 0 ≤ t → HasDerivWithinAt f 0 (Ici 0) t)
    {s : ℝ} (hs : 0 ≤ s) : f s = f 0 := by
  have hk := (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C:=0) (f':=fun _ => 0) (fun t ht => hd t ht)
    (fun _ _ => le_of_eq norm_zero) (show (0:ℝ) ∈ Ici 0 from le_rfl) (show s ∈ Ici 0 from hs)
  simpa [sub_eq_zero] using hk

variable [CompleteSpace V]

def primitive (f : ℝ → V) (x : ℝ) := ∫ y in (0:ℝ)..x, f (max y 0)

lemma primitive_deriv {f : ℝ → V} (h : ContinuousOn f (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (primitive f) (f t) t := by
  have hc : Continuous (fun y : ℝ => f (max y 0)) :=
    h.comp_continuous (continuous_id.max continuous_const) (fun _ => le_max_right _ _)
  have hu := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  exact hu.congr_deriv (congrArg f (max_eq_left ht))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T R : ℝ → Op H} {t : ℝ}

lemma strong {T' : Op H} (ht : HasDerivWithinAt T T' (Ici 0) t) :
    StrongDeriv T T' t := fun v =>
  ((ContinuousLinearMap.apply ℂ H v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t ht

variable [CompleteSpace H]

lemma operator_deriv {ι : Type*} (e : HilbertBasis ι ℂ H) (hc : ContinuousOn R (Ici 0))
    (hd : ∀ s, 0 ≤ s → ∀ i, HasDerivWithinAt (fun u => T u (e i)) (R s (e i)) (Ici 0) s)
    (ht : 0 ≤ t) : HasDerivWithinAt T (R t) (Ici 0) t := by
  let P := fun s => primitive R s + T 0
  have hp (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt P (R s) (Ici 0) s :=
    (primitive_deriv hc hs).hasDerivWithinAt.add_const _
  have he (s : ℝ) (hs : 0 ≤ s) : T s = P s := by
    apply ext e
    intro i
    have hd' (r : ℝ) (hr : 0 ≤ r) : HasDerivWithinAt
        (fun y => T y (e i) - P y (e i)) 0 (Ici 0) r := by
      exact ((hd r hr i).sub (strong (hp r hr) (e i))).congr_deriv (sub_self _)
    simpa [P,primitive,sub_eq_zero] using constant hd' hs
  exact (hp t ht).congr he (he t ht)

end Kpz.Profile.Schur.HalfLine
