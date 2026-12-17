import Kpz.ThermalPressure.CutoffVariation

/-!
# Boundary coefficients from the width summation by parts
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open Set
variable {p q : ℕ} {F : Family d} {s M : ℝ}

/-- Neighbour terms that survive commuting horizontal shifts past the cutoff.
The omitted width zero has zero coefficient since the cutoff is constant there. -/
def edgeWeight (C : Cutoff) (M : ℝ) : Family d →ₗ[ℂ] Family d where
  toFun F i z :=
    ((C.atScale M (width i-1) - C.atScale M (width i) : ℝ):ℂ) * F (i.1,i.2-1) z +
    ((C.atScale M (width i+1) - C.atScale M (width i) : ℝ):ℂ) * F (i.1,i.2+1) z
  map_add' F G := by ext i z; simp only [Pi.add_apply]; ring
  map_smul' a F := by ext i z; simp only [Pi.smul_apply, smul_eq_mul,RingHom.id_apply]; ring

lemma edgeWeight_apply (C : Cutoff) (M : ℝ) (F : Family d) (i : RowIndex d) (z : ℂ) :
    edgeWeight C M F i z =
      ((C.atScale M (width i-1) - C.atScale M (width i) : ℝ):ℂ) * F (i.1,i.2-1) z +
      ((C.atScale M (width i+1) - C.atScale M (width i) : ℝ):ℂ) * F (i.1,i.2+1) z := rfl

lemma edgeWeight_zero (C : Cutoff) (hM : 0 < M)
    (hs : width i ∉ Icc (M-1) (2*M+1)) (F : Family d) (z : ℂ) :
    edgeWeight C M F i z = 0 := by
  rw [edgeWeight_apply]
  rcases lt_or_ge (width i) (M-1) with h|h
  · simp only [C.scale_left hM (show width i-1 ≤ M by linarith),
      C.scale_left hM (show width i ≤ M by linarith),
      C.scale_left hM (show width i+1 ≤ M by linarith), sub_self, Complex.ofReal_zero,zero_mul,
      add_zero]
  have h' : 2*M+1 < width i := lt_of_not_ge fun hn => hs ⟨h,hn⟩
  simp only [C.scale_right hM (show 2*M ≤ width i-1 by linarith),
    C.scale_right hM (show 2*M ≤ width i by linarith),
    C.scale_right hM (show 2*M ≤ width i+1 by linarith), sub_self, Complex.ofReal_zero,zero_mul,
    add_zero]

lemma edgeWeight_first (C : Cutoff) (hM : 2 ≤ M) (a : Jet.Plane d) (F : Family d) (z : ℂ) :
    edgeWeight C M F (a,0) z = 0 := by
  rw [edgeWeight_apply, show width (a,0) = 1 by simp [width]]
  have hM' : 0 < M := by linarith
  simp only [C.scale_left hM' (show 0 ≤ M by linarith),
    C.scale_left hM' (show 1 ≤ M by linarith),
    C.scale_left hM' (show 1+1 ≤ M by linarith), sub_self, Complex.ofReal_zero,zero_mul,
    add_zero]

/-- A single difference of a slowly varying weight cancels the opposite signs of
the two cutoff increments. -/
lemma edgeWeight_scalar {a b D A B X : ℝ} {l c r : ℂ}
    (hM : 0 < M) (ha : |a| ≤ D/M) (hb : |b| ≤ D/M) (hd : |a+b| ≤ D/M^2)
    (hc : ‖c‖ ≤ A * M * X) (hl : ‖c-l‖ ≤ B * X) (hr : ‖r-c‖ ≤ B * X) :
    M * ‖(a:ℂ)*l + (b:ℂ)*r‖ ≤ D * (A+B+B) * X := by
  rw [show (a:ℂ)*l + (b:ℂ)*r = ((a+b:ℝ):ℂ)*c + (a:ℂ)*(l-c) + (b:ℂ)*(r-c)
    by push_cast;ring]
  have hm {x w : ℝ} {y : ℂ} {z : ℝ} (hx : |x| ≤ w) (hy : ‖y‖ ≤ z) :
      ‖(x:ℂ) * y‖ ≤ w * z := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul hx hy (norm_nonneg _) ((abs_nonneg _).trans hx)
  refine (mul_le_mul_of_nonneg_left ((norm_add_le ..).trans
    (add_le_add ((norm_add_le ..).trans (add_le_add (hm hd hc) (hm ha ((norm_sub_rev l c).trans_le hl)))) (hm hb hr)))
    hM.le).trans_eq ?_
  field_simp

lemma AxisBound.transition (h : AxisBound p q F) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ M : ℝ, 2 ≤ M →
      ∀ i (u : ℝ), width i ∈ Icc (M-2) (2*M+1) →
        ‖F i u‖ ≤ A * (M^p / (M+|u|)^q) := by
  obtain ⟨A,hA,h⟩ := h
  refine ⟨A*3^p*3^q,by positivity, fun M hM i u hi => (h i u).trans ?_⟩
  have hw := width_one i
  have hw' : 0 ≤ width i := by linarith
  have hM' : 0 < M := by linarith
  have h₁ : width i ≤ 3*M := by linarith [hi.2]
  have h₂ : (M+|u|)/3 ≤ scale i u := by
    rw [scale,Complex.ofReal_re]
    linarith [hi.1,abs_nonneg u]
  calc
    _ ≤ A * (3*M)^p / ((M+|u|)/3)^q := by gcongr
    _ = _ := by rw [mul_pow,div_pow,div_div_eq_mul_div];ring

/-- The boundary operator improves growth in the width variable by two powers. -/
theorem edgeWeight_decay (C : Cutoff) (h : AxisBound (p+1) q F)
    (g : AxisBound p q (forward F)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ M : ℝ, 2 ≤ M →
      ∀ i (u : ℝ), M * ‖edgeWeight C M F i u‖ ≤ A * (M^p / (M+|u|)^q) := by
  obtain ⟨A,hA,ha⟩ := h.transition
  obtain ⟨B,hB,hb⟩ := g.transition
  obtain ⟨D,hD,hd⟩ := cutoff_differences C
  have hz : 0 ≤ D * (A+B+B) := by positivity
  refine ⟨_,hz,fun M hM i u => ?_⟩
  have hM' : 0 < M := by linarith
  by_cases hi : width i ∈ Icc (M-1) (2*M+1)
  · rcases i with ⟨a,n|n⟩
    · rw [edgeWeight_first C hM, norm_zero, mul_zero]
      positivity
    obtain ⟨hl,hr,hs⟩ := hd M hM' (width (a,n+1))
    have hu : width (a,n+1) ∈ Icc (M-2) (2*M+1) := ⟨by linarith [hi.1],hi.2⟩
    have he : width (a,n)+1 = width (a,n+1) := by simp [width,add_assoc]
    have hp : width (a,n) ∈ Icc (M-2) (2*M+1) :=
      ⟨by linarith [hi.1], by linarith [hi.2]⟩
    refine edgeWeight_scalar hM' hl hr hs ((ha M hM _ u hu).trans_eq ?_)
      (hb M hM _ u hp) (hb M hM _ u hu)
    rw [pow_succ]
    ring
  rw [edgeWeight_zero C hM' hi,norm_zero,mul_zero]
  positivity


end Kpz.ThermalPressure
