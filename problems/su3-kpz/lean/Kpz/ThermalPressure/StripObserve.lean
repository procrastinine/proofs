import Kpz.ThermalPressure.StripTest

/-!
# The contact term acts on every local charge, with an error linear in the aperture loss
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open Jet Set ThermalHierarchy
variable {f : ℂ → ℂ} {A C t : ℝ}

lemma stripJet_one (j : ℕ) (x : ℝ) :
    stripJet j 1 x = (-1:ℝ)^j * iteratedDeriv j strip x := by simp [stripJet]

lemma stripJet_linear (j : ℕ) (ht : t ∈ Icc (1/2:ℝ) 1) :
    Integrable (fun x => stripJet j t x * (1+|x|)) := by
  obtain ⟨D,hD,hd⟩ := stripJet_fourth j
  apply Integrable.mono' ((cauchy_kernel (show (0:ℝ) < 1 by norm_num)).1.const_mul D)
    (((stripJet_cont _ _).mul (by fun_prop)).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro x
  simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < 1+|x| by positivity)]
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  calc
    _ = |stripJet j t x| * (1+|x|)^3 := by ring
    _ ≤ |stripJet j t x| * (1+|x|)^4 := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by simp) (by decide)) (abs_nonneg _)
    _ ≤ _ := hd t ht x

lemma jet_correction (j : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc (1/2:ℝ) 1, ∀ {A : ℝ} {w : ℝ → ℝ},
      LinearTest w A → Integrable (fun y => stripJet j t y * w y) →
      |(∫ y, stripJet j 1 y * w y) - ∫ y, stripJet j t y * w y| ≤ D*(1-t)*A := by
  obtain ⟨D,hD,hd⟩ := stripJet_adjust j
  refine ⟨D*π,by positivity,fun t ht A w hw hi => ?_⟩
  have ha := hw.nonneg
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  rw [←integral_sub (hw.integrable (stripJet_linear j (by norm_num))) hi,← Real.norm_eq_abs]
  obtain ⟨hc,hc'⟩ := cauchy_kernel (show (0:ℝ) < 1 by norm_num)
  refine (norm_integral_le_of_norm_le (hc.const_mul (D*(1-t)*A)) ?_).trans ?_
  swap
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hc' (by positivity)).trans_eq ?_
    ring
  refine .of_forall fun y => ?_
  rw [← sub_mul,Real.norm_eq_abs,abs_mul,abs_sub_comm]
  refine (mul_le_mul_of_nonneg_left (hw.growth _) (abs_nonneg _)).trans ?_
  rw [mul_left_comm, show D*(1-t)*A*(1/(1+|y|)^2) = A*(D*(1-t)*(1/(1+|y|)^2)) by ring]
  exact mul_le_mul_of_nonneg_left (hd t ht y) ha

lemma central_correction (j : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc (1/2:ℝ) 1, ∀ {C : ℝ} {f : ℂ → ℂ},
      Strip.Bounds f t C → ∀ {A : ℝ}, LinearTest (Strip.sides f t) A →
      |(∫ y, stripJet j 1 y * Strip.sides f t y) -
        iteratedDeriv j (fun y : ℝ => (f y).re) 0| ≤ D*(1-t)*A := by
  obtain ⟨D,hD,hd⟩ := jet_correction j
  refine ⟨D,hD,fun t ht C f hf A hw => ?_⟩
  obtain ⟨_,_,hh⟩ := stripJet_leg hf j
  have hi := (hh 0 (by norm_num)).1
  simp only [sub_zero] at hi
  rw [stripJet_center hf j (by norm_num : |(0:ℝ)| < 1)]
  simp only [sub_zero]
  exact hd t ht hw hi

lemma aperture_correction :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc (1/2:ℝ) 1, ∀ {C : ℝ} {f : ℂ → ℂ},
      Strip.Bounds f t C → ∀ {A : ℝ}, LinearTest (Strip.sides f t) A → ∀ x,
      |Jet.extend (Strip.sides f t) x - (f x).re| ≤ D*(1-t)*A*(1+|x|) := by
  obtain ⟨D,hD,hd⟩ := jet_correction 0
  refine ⟨D,hD,fun t ht C f hf A hw x => ?_⟩
  have hs := hw.shift x
  have hh := hd t ht hs (hs.integrable (stripJet_linear 0 ht))
  rw [←hf.extension,Jet.extend,←integral_add_right_eq_self
    (fun y => strip (x-y) * Strip.sides f t y) x,← integral_add_right_eq_self
    (fun y => Strip.density 0 t (y-x) * Strip.sides f t y) x]
  simp only [add_sub_cancel_right]
  simp_rw [show ∀ y : ℝ, strip (x-(y+x)) = strip y from
    fun y => by rw [strip_symm,add_sub_cancel_right]]
  simpa only [stripJet_zero,Strip.density_zero,div_one,mul_assoc] using hh

end Kpz.ThermalPressure
