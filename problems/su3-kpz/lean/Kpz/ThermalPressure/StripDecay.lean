import Kpz.ThermalPressure.StripProfile
import Kpz.Profile.WaveSchurPicard

/-!
# Decay and total mass of a strip profile of any order
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open Jet ThermalHierarchy Set
open scoped ContDiff

/-- Differentiation preserves the strip density times a smooth function of tanh.
Only the values of that function on [−1,1] will be needed. -/
lemma strip_jet_factor (j : ℕ) :
    ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧
      ∀ x, iteratedDeriv j strip x = strip x * P (tanh (π*x)) := by
  induction j with
  | zero => exact ⟨fun _ => 1,contDiff_const,fun x => by simp⟩
  | succ j ih =>
    obtain ⟨P,hP,h⟩ := ih
    have hp : ContDiff ℝ (∞+1) P := by simpa using hP
    have hd : ContDiff ℝ ∞ (deriv P) := hp.deriv'
    refine ⟨fun y => π*((1-y^2)*deriv P y-y*P y),by fun_prop,fun x => ?_⟩
    have ht : HasDerivAt (fun y : ℝ => tanh (π*y)) ((1-tanh (π*x)^2)*π) x := by
      have hh := (Schur.Picard.tangent (π*x)).comp x ((hasDerivAt_id' x).const_mul π)
      simpa only [Function.comp_def,mul_one] using hh
    have he : iteratedDeriv j strip = fun y => strip y * P (tanh (π*y)) := funext h
    rw [iteratedDeriv_succ,he]
    refine ((Cauchy.deriv_strip x).mul
      (((hP.differentiable (by simp)) _).hasDerivAt.comp x ht)).deriv.trans ?_
    simp only [initial,ite_eq_right (show (1:Fin 2) ≠ 0 by decide),Function.comp_def]
    ring

lemma strip_jet_decay (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |iteratedDeriv j strip x| ≤ C*strip x := by
  obtain ⟨P,hp,h⟩ := strip_jet_factor j
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn
    hp.continuous.continuousOn
  refine ⟨C,(norm_nonneg _).trans (hC 0 (by simp)),fun x => ?_⟩
  rw [h,abs_mul,abs_of_pos (strip_pos x),mul_comm]
  exact mul_le_mul_of_nonneg_right (by
    rw [←Real.norm_eq_abs]
    exact hC _ (abs_le.mp (abs_tanh_lt_one _).le)) (strip_pos _).le

lemma strip_jet_integrable (j : ℕ) : Integrable (iteratedDeriv j strip) := by
  obtain ⟨C,_,h⟩ := strip_jet_decay j
  exact (strip_integrable.const_mul C).mono'
    (strip_jet_smooth j).continuous.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs];exact h x)

lemma strip_jet_limit {l : Filter ℝ} (hl : Tendsto (fun x : ℝ => |x|) l atTop) (j : ℕ) :
    Tendsto (iteratedDeriv j strip) l (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := strip_jet_decay j
  have he := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    ((tendsto_const_nhds (x:=(1:ℝ)) |>.add_atTop hl).atTop_pow₀ (by decide : (2:ℕ) ≠ 0))
  have ht : Tendsto (fun x : ℝ => C * (1/(1+|x|)^2)) l (𝓝 0) := by
    simpa only [mul_zero] using he.const_mul C
  exact squeeze_zero_norm (fun x => by
    rw [Real.norm_eq_abs]
    exact (h x).trans (mul_le_mul_of_nonneg_left (strip_le x) hC)) ht

lemma strip_jet_mass (j : ℕ) :
    (∫ x : ℝ, iteratedDeriv j strip x) = if j = 0 then 1/2 else 0 := by
  cases j with
  | zero => simpa using strip_mass
  | succ j =>
    have hd (x) : HasDerivAt (iteratedDeriv j strip) (iteratedDeriv (j+1) strip x) x := by
      rw [iteratedDeriv_succ]
      exact ((strip_jet_smooth j).differentiable (by simp) x).hasDerivAt
    rw [integral_of_hasDerivAt_of_tendsto hd (strip_jet_integrable _)
      (strip_jet_limit tendsto_abs_atBot_atTop j) (strip_jet_limit tendsto_abs_atTop_atTop j)]
    simp

end Kpz.ThermalPressure
