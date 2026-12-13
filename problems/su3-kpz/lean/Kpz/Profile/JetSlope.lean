import Kpz.Profile.JetBoundary

/-!
# The frequency source

Differentiating after writing the integral with the strip density
fixed gives the frequency version of the Green relation. The source
at the first width is the negative derivative of the strip density.
-/
noncomputable section

open Real Filter Set MeasureTheory

namespace Kpz.Profile.Cut.Jet
open Scatter.Cell

open scoped Topology

namespace Cauchy

variable {b u v : ℝ}


lemma shifted (f : ℝ → ℝ) (u : ℝ) :
    extend f u = ∫ y, strip y * f (u-y) := by
  have h := integral_sub_left_eq_self (fun x => strip (u-x) * f x) volume u
  simpa [extend] using h.symm

lemma deriv_extend (hb : 0 < b) (u : ℝ) :
    HasDerivAt (extend (law b)) (-extend (slopeLaw b) u) u := by
  let C := 2/b * (2/(π*b))
  have hC (x : ℝ) : |slopeLaw b x| ≤ C := by
    apply (slopeLaw_bound hb x).trans
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (law_bound hb x)) (by positivity)
  have hi (x : ℝ) : Integrable (fun y => strip y * law b (x-y)) :=
    integrable_weighted_at strip_integrable (g := fun _ : Unit => fun y => law b (x-y))
      (fun _ => (law_continuous hb).measurable.comp (measurable_const.sub measurable_id))
      (fun _ y => law_bound hb _) ()
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (𝕜 := ℝ) (x₀ := u) (s := Set.univ)
    (F := fun x y => strip y * law b (x-y))
    (F' := fun x y => -(strip y * slopeLaw b (x-y)))
    (bound := fun y => strip y * C)
    Filter.univ_mem (.of_forall fun x => (hi x).aestronglyMeasurable) (hi u)
    (Measurable.aestronglyMeasurable (by
      have hh : Measurable (slopeLaw b) := by unfold slopeLaw law denominator; fun_prop
      exact (strip_measurable.mul (hh.comp (measurable_const.sub measurable_id))).neg))
    (.of_forall fun y x _ => by
      rw [norm_neg,Real.norm_eq_abs,abs_mul,abs_of_pos (strip_pos _)]
      exact mul_le_mul_of_nonneg_left (hC _) (strip_pos _).le)
    (strip_integrable.mul_const C) (.of_forall fun y x _ => by
      have hx := ((deriv hb (x-y)).comp x ((hasDerivAt_id' x).sub_const y)).const_mul (strip y)
      simpa only [Function.comp_def, mul_one, mul_neg] using hx)
  have he := h.2
  rw [integral_neg] at he
  simpa only [funext (shifted (law b)),shifted] using he

lemma deriv_strip (u : ℝ) : HasDerivAt strip (-initial 1 u) u := by
  have hh := ((hasDerivAt_id' u).const_mul π).cosh
  have hp := Real.cosh_pos (π*u)
  have hn := (mul_pos (show (0:ℝ) < 2 by norm_num) hp).ne'
  unfold strip
  refine ((hh.const_mul 2).inv hn).congr_deriv ?_
  simp only [initial,ite_eq_right (by decide : (1:Fin 2) ≠ 0),strip,Real.tanh_eq_sinh_div_cosh]
  field_simp

theorem recover_slope (hb : 1 < b) (u : ℝ) :
    slopeLaw b u = extend (slopeLaw (b+1)) u + extend (slopeLaw (b-1)) u := by
  have hd := (deriv_extend (by linarith : 0 < b+1) u).add
    (deriv_extend (by linarith : 0 < b-1) u)
  have hh : law b = extend (law (b+1)) + extend (law (b-1)) := funext (recover hb)
  have h := deriv (by linarith : 0 < b) u
  rw [hh] at h
  have h1 := h.unique hd
  linarith

theorem first_slope (u : ℝ) : slopeLaw 1 u = extend (slopeLaw 2) u + initial 1 u := by
  have hd := (deriv_extend (show (0:ℝ)<2 by norm_num) u).add (deriv_strip u)
  have hh : law 1 = extend (law 2) + strip := funext first
  have h := deriv (show (0:ℝ)<1 by norm_num) u
  rw [hh] at h
  have h1 := h.unique hd
  linarith

def component (j : Fin 2) (b u : ℝ) := if j = 0 then law b u else slopeLaw b u

lemma component_bound (j : Fin 2) (hb : 0 < b) :
    ∃ C : ℝ, ∀ u, |component j b u| ≤ C := by
  by_cases hj : j = 0
  · exact ⟨_,by simpa only [component,hj,ite_true] using law_bound hb⟩
  · refine ⟨2/b*(2/(π*b)),fun u => ?_⟩
    rw [component,ite_eq_right hj]
    exact (slopeLaw_bound hb u).trans
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (law_bound hb u)) (by positivity))

lemma component_measurable (j : Fin 2) (b : ℝ) : Measurable (component j b) := by
  unfold component slopeLaw law denominator
  split <;> fun_prop

lemma component_integrable (j : Fin 2) (hb : 0 < b) : Integrable (component j b) := by
  unfold component
  split
  · exact (size hb).1
  · exact slopeLaw_int hb

lemma component_zero (j : Fin 2) (u : ℝ) : component j 0 u = 0 := by
  simp [component,slopeLaw,law]

lemma extend_zero (j : Fin 2) (u : ℝ) : extend (component j 0) u = 0 := by
  simp [extend,component_zero]

theorem relation (j : Fin 2) (hb : 1 ≤ b) (u : ℝ) :
    component j b u = extend (component j (b-1)) u + extend (component j (b+1)) u +
      (if b = 1 then initial j u else 0) := by
  rcases eq_or_lt_of_le hb with h|h
  · subst b
    rw [sub_self,extend_zero,zero_add,ite_eq_left (rfl : (1:ℝ)=1), show (1:ℝ)+1=2 by norm_num]
    fin_cases j
    · exact first u
    · exact first_slope u
  · rw [ite_eq_right h.ne',add_zero,add_comm]
    fin_cases j
    · exact recover h u
    · exact recover_slope h u

end Cauchy
end Kpz.Profile.Cut.Jet
