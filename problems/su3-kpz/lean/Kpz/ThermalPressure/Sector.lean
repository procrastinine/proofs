import Kpz.ThermalPressure.Harmonic

/-!
# Uniformity on smaller sectors at large width or rapidity
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


/-- A single aperture and a common threshold for all rectangles. -/
def Remote (P : RowIndex d → ℂ → Prop) : Prop :=
  ∃ R : ℝ, 1 ≤ R ∧ ∀ i z, R * (1+|z.im|) ≤ scale i z → P i z

namespace Remote
variable {P Q : RowIndex d → ℂ → Prop}

lemma all (h : ∀ i z, P i z) : Remote P :=
  ⟨1,le_rfl,fun i z _ => h i z⟩

lemma mono (h : Remote P) (f : ∀ i z, P i z → Q i z) : Remote Q := by
  obtain ⟨R,hr,hR⟩ := h
  exact ⟨R,hr,fun i z ht => f i z (hR i z ht)⟩

lemma and (h : Remote P) (g : Remote Q) : Remote fun i z => P i z ∧ Q i z := by
  obtain ⟨R,hr,hR⟩ := h
  obtain ⟨S,hs,hS⟩ := g
  exact ⟨max R S,hr.trans (le_max_left _ _),fun i z ht =>
    ⟨hR i z (le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) ht),
      hS i z (le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) ht)⟩⟩

lemma cone_far (d : ℕ) (L : ℝ) :
    Remote fun (i : RowIndex d) z => cone i.2 z ∧ L ≤ scale i z := by
  refine ⟨max L 8,le_trans (by norm_num) (le_max_right _ _),?_⟩
  intro i z h
  have hm := le_max_right L 8
  rw [mul_add,mul_one] at h
  change 8 * |z.im| ≤ scale i z ∧ L ≤ scale i z
  constructor <;> nlinarith [le_max_left L 8,abs_nonneg z.im]

lemma far (d : ℕ) (L : ℝ) : Remote fun (i : RowIndex d) z => L ≤ scale i z :=
  (cone_far d L).mono fun _ _ he => he.2

lemma finite_all {I : Type} [Fintype I] {R : I → RowIndex d → ℂ → Prop}
    (h : ∀ a, Remote (R a)) : Remote fun i z => ∀ a, R a i z := by
  choose S hs ht using h
  obtain ⟨L,hL⟩ := (Set.finite_range S).bddAbove
  refine ⟨max L 1,le_max_right _ _,?_⟩
  intro i z h a
  exact ht a i z (le_trans (mul_le_mul_of_nonneg_right
    ((hL (Set.mem_range_self a)).trans (le_max_left _ _)) (by positivity)) h)

lemma nearby (h : Remote P) :
    Remote fun (i : RowIndex d) z => ∀ j, width i ≤ 2*width j → width j ≤ 2*width i →
      ∀ w : ℂ, ‖w-z‖ ≤ 1 → P j w := by
  obtain ⟨R,hr,hR⟩ := h
  refine ⟨8*R,by linarith,fun i z hs j hj _ w hw => hR j w ?_⟩
  have hi : |w.im| ≤ 1+|z.im| := by
    have hu := abs_le.mp ((Complex.abs_im_le_norm (w-z)).trans hw)
    rw [Complex.sub_im] at hu
    exact abs_le.mpr ⟨by linarith [neg_le_abs z.im],by linarith [le_abs_self z.im]⟩
  have he : |z.re| ≤ 1+|w.re| := by
    rw [norm_sub_rev] at hw
    have hu := abs_le.mp ((Complex.abs_re_le_norm (z-w)).trans hw)
    rw [Complex.sub_re] at hu
    exact abs_le.mpr ⟨by linarith [neg_le_abs w.re],by linarith [le_abs_self w.re]⟩
  have hu : scale i z ≤ 3 * scale j w := by
    unfold scale;linarith [width_one j,abs_nonneg w.re]
  nlinarith [abs_nonneg z.im,mul_le_mul_of_nonneg_left hi (by linarith : 0 ≤ R)]

end Remote

end Kpz.ThermalPressure
