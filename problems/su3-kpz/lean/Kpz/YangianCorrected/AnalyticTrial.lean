import Kpz.YangianCorrected.CutRatio
import Kpz.YangianCorrected.JetFusion

/-!
# Trial matrices on an interval with independent corrections

The formal series is needed only for factorization on severed cuts.
All analytic bounds use one fixed rapidity disc.
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Symmetric
open Ring Metric

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]

variable {ι : Type*} [DecidableEq ι] {p s : ℕ} {b : ℝ}

structure Trial (A : Type*) [NormedRing A] [NormedAlgebra ℂ A]
    (ι : Type*) [DecidableEq ι] (p s : ℕ) (b : ℝ) where
  value : (ι → ℂ) → ℂ → A
  expansion : (ι → ℂ) → PowerSeries A
  close : ∀ v, (∀ i, ‖v i‖ ≤ Real.sqrt s) → ∀ z : ℂ, ‖z‖ < b → ‖value v z - 1‖ ≤ 1/2
  vertical : ∀ v, (∀ i, ‖v i‖ ≤ Real.sqrt s) → DifferentiableOn ℂ (value v) (ball 0 b)
  horizontal : ∀ v, (∀ i, ‖v i‖ ≤ Real.sqrt s) → ∀ z : ℂ, ‖z‖ < b → ∀ i,
    DifferentiableOn ℂ (fun w => value (Function.update v i w) z) (ball 0 (Real.sqrt s))
  jet : ∀ v, Jet (Doublet.order p s) (value v) (expansion v)

namespace Trial

variable {X Y U V W : Trial A ι p s b} {z : ℂ} {v : ι → ℂ}

omit [CompleteSpace A] in
lemma norm (X : Trial A ι p s b) (hv : ∀ i, ‖v i‖ ≤ Real.sqrt s) (hz : ‖z‖ < b) :
    ‖X.value v z‖ ≤ 2 := by
  have h := norm_le_norm_sub_add (X.value v z) 1
  rw [norm_one] at h
  linarith only [h,X.close v hv z hz]

lemma quotient_norm (X Y : Trial A ι p s b) (hv : ∀ i, ‖v i‖ ≤ Real.sqrt s) (hz : ‖z‖ < b) :
    ‖X.value v z * inverse (Y.value v z)‖ ≤ 4 :=
  (norm_mul_le ..).trans ((mul_le_mul (X.norm hv hz) (near_inverse (Y.close v hv z hz)).2
    (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))

lemma quotient_diff (X Y : Trial A ι p s b) (hv : ∀ i, ‖v i‖ ≤ Real.sqrt s)
    (hz : ‖z‖ < b) (i : ι) :
    DifferentiableOn ℂ (fun w => X.value (Function.update v i w) z *
      inverse (Y.value (Function.update v i w) z)) (ball 0 (Real.sqrt s)) := by
  refine (X.horizontal v hv z hz i).mul ((Y.horizontal v hv z hz i).inverse ?_)
  intro w hw
  rw [mem_ball,dist_zero_right] at hw
  refine (near_inverse (Y.close _ ?_ z hz)).1
  intro j
  by_cases he : j = i
  · simpa [he] using hw.le
  · simpa [Function.update_of_ne he] using hv j

omit [CompleteSpace A] in
theorem factor (hb : 0 < b) (hs : 0 < s) (hv : ∀ i, ‖v i‖ ≤ Real.sqrt s)
    (hz : ‖z‖ ≤ b/2) (he : X.expansion v = U.expansion v * W.expansion v) :
    ‖X.value v z - U.value v z * W.value v z‖ ≤ 6 / (s:ℝ)^p := by
  have h := X.jet v
  rw [he] at h
  have hu := (U.jet v).mul (W.jet v)
  refine Doublet.small_defect (f:=fun a => X.value v a - U.value v a * W.value v a)
    hb (by norm_num) hs ((X.vertical v hv).sub ((U.vertical v hv).mul (W.vertical v hv)))
    (sub_eq_zero.mpr (h.initial.trans hu.initial.symm)) ?_ (h.cancel hu) hz
  intro a ha
  exact (norm_sub_le ..).trans ((add_le_add (X.norm hv ha)
    ((norm_mul_le ..).trans (mul_le_mul (U.norm hv ha) (W.norm hv ha) (norm_nonneg _)
      (by norm_num)))).trans_eq (by norm_num))

theorem at_cut (hb : 0 < b) (hs : 0 < s) (hv : ∀ i, ‖v i‖ ≤ Real.sqrt s)
    (hz : ‖z‖ ≤ b/2) (hx : X.expansion v = U.expansion v * W.expansion v)
    (hy : Y.expansion v = V.expansion v * W.expansion v) :
    ‖X.value v z * inverse (Y.value v z) - U.value v z * inverse (V.value v z)‖
      ≤ 10 * (6 / (s:ℝ)^p) := by
  have h : ‖z‖ < b := by linarith
  obtain ⟨h₁,h₂⟩ := near_inverse (Y.close v hv z h)
  exact quotient_estimate h₁ (near_inverse (V.close v hv z h)).1 h₂ (U.quotient_norm V hv h)
    (factor hb hs hv hz hx) (factor hb hs hv hz hy)

end Trial
end Kpz.Yangian.Corrected.Symmetric
