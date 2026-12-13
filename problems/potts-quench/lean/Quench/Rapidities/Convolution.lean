module

public import Quench.Rapidities.SmoothKernel
public import Quench.Rapidities.Tangent

/-!
# A common bounded test of the density and its derivative
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

variable {P Q W : ℝ → ℝ}

/-- Fix `x` first. The test of the translated density is an average with
the nonnegative kernel `P` over the original bounded staircase. -/
def average (P W : ℝ → ℝ) (x s : ℝ) := ∫ y, P (x-s-y) * W y

theorem average_measurable (hp : Measurable P) (hw : Measurable W) (x : ℝ) :
    Measurable (average P W x) := by
  let T (w : ℝ × ℝ) := P (x-w.1-w.2) * W w.2
  have hm : Measurable T := (hp.comp ((measurable_const.sub measurable_fst).sub
    measurable_snd)).mul (hw.comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem average_unit (hp : Integrable P) (hp₀ : ∀ y, 0 ≤ P y) (hp₁ : (∫ y, P y) ≤ 1)
    (hw : Measurable W) (hw₁ : ∀ y, W y ∈ Set.Icc (0:ℝ) 1) (x s : ℝ) :
    average P W x s ∈ Set.Icc (0:ℝ) 1 := by
  have hi := hp.comp_sub_left (x-s)
  refine ⟨integral_nonneg (fun y => mul_nonneg (hp₀ _) (hw₁ y).1),?_⟩
  refine (integral_mono (hi.mul_bdd hw.aestronglyMeasurable (.of_forall (row_norm hw₁)))
    hi (fun y => mul_le_of_le_one_right (hp₀ _) (hw₁ y).2)).trans ?_
  rw [integral_sub_left_eq_self]
  exact hp₁

theorem convolution_flip (P Q : ℝ → ℝ) (x : ℝ) :
    (∫ y, Q (x-y) * P y) = ∫ s, Q s * P (x-s) := by
  rw [← integral_sub_left_eq_self (fun y => Q (x-y) * P y) volume x]
  simp only [sub_sub_cancel]

theorem convolution_average (hp : Integrable P) (hq : Integrable Q)
    (hp' : Measurable P) (hq' : Measurable Q)
    (hw : Measurable W) (hw₁ : ∀ y, W y ∈ Set.Icc (0:ℝ) 1) (x : ℝ) :
    (∫ y, (∫ s, Q (x-y-s)*P s) * W y) = ∫ s, Q s * average P W x s := by
  let T (w : ℝ × ℝ) := Q w.1 * P (x-w.1-w.2)
  have hm : Measurable T := (hq'.comp measurable_fst).mul
    (hp'.comp ((measurable_const.sub measurable_fst).sub measurable_snd))
  have hi : Integrable T (volume.prod volume) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨.of_forall (fun s => (hp.comp_sub_left (x-s)).const_mul (Q s)),?_⟩
    have he (s : ℝ) : (∫ y, ‖T (s,y)‖) = ‖Q s‖ * (∫ y, ‖P y‖) := by
      simp only [T,norm_mul,integral_const_mul]
      rw [integral_sub_left_eq_self (fun y => ‖P y‖) volume (x-s)]
    simp_rw [he]
    exact hq.norm.mul_const _
  have hj : Integrable (fun w : ℝ × ℝ => T w * W w.2) (volume.prod volume) :=
    hi.mul_bdd (hw.comp measurable_snd).aestronglyMeasurable (.of_forall fun _ => row_norm hw₁ _)
  have he (y : ℝ) : (∫ s, Q (x-y-s)*P s) * W y = ∫ s, T (s,y) * W y := by
    rw [convolution_flip P Q (x-y),integral_mul_const]
    simp only [T,sub_right_comm x y]
  simp_rw [he]
  rw [← integral_prod_symm _ hj,integral_prod _ hj]
  simp only [T,mul_assoc,integral_const_mul,average]

theorem slope_smoothed (hp : Integrable P) (hp' : Measurable P) (hp₀ : ∀ y, 0 ≤ P y)
    (hp₁ : (∫ y, P y) ≤ 1) (hw : Measurable W) (hw₁ : ∀ y, W y ∈ Set.Icc (0:ℝ) 1)
    {L : ℝ} (hL : 1 < L) (hx : 0 ≤ x)
    (he : (∫ y, smoothing P (x-y) * W y) < L * tail x) :
    0 < L*density x + (∫ y, deriv (smoothing P) (x-y) * W y) := by
  unfold smoothing at he
  rw [convolution_average hp density_integrable hp' density_continuous.measurable hw hw₁ x] at he
  simp_rw [(show ∀ s, deriv (smoothing P) s = _ from fun s => (smoothing_deriv hp s).deriv)]
  rw [convolution_average hp density_slope_integrable hp' density_slope_continuous.measurable
    hw hw₁ x]
  exact slope_right hL hx (average_measurable hp' hw x) (average_unit hp hp₀ hp₁ hw hw₁ x) he

end Quench.Bethe
end
