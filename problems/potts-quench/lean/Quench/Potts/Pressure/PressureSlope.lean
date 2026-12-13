module

public import Quench.Potts.Pressure.PressureMajorant

/-!
# The endpoint cost of the vacuum, determined by one pressure value
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Vacuum

open Real Inversion

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {l : ℝ} {n : ℕ}
  (Ω : Vacuum (finRotate n) C) (P : Bulk l)

omit [Nonempty C] in
theorem majorant_deriv (hl : 0 ≤ l) (hl' : l < π/2) :
    HasDerivAt (fun x : ℝ => log (‖amplitude l (1-x)‖^2) - (P.φ x).re +
      cost C (angle l x) * (2 - Ω.energy / n))
      (-(2*slopeCost l) - P.slope + clock l * (2 - Ω.energy / n)) 0 := by
  have ha : HasDerivAt (fun x : ℂ => amplitude l (1-x)) (-(slopeCost l:ℂ)) ((0:ℝ):ℂ) := by
    rw [Complex.ofReal_zero]
    exact amplitude_deriv hl hl'
  have hp : HasDerivAt P.φ (P.slope:ℂ) ((0:ℝ):ℂ) := by
    rw [Complex.ofReal_zero]
    exact P.deriv
  have hw := (cost_slope (C := C) _).comp 0 (angle_deriv hl hl')
  have h := (ha.comp_ofReal.norm_sq.log
    (by simp [amplitude_one hl hl'])).sub hp.real_of_complex
  convert h.add (hw.mul_const (2 - Ω.energy / n)) using 1
  · rfl
  simp [amplitude_one hl hl',Complex.inner]

theorem slope_lower (hn : 0 < n) (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2) : n * P.slope ≤ Ω.line.initial l := by
  have hd := (Ω.majorant_deriv P hl hl').tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
  have hp : 0 ≤ -(2*slopeCost l) - P.slope + clock l * (2 - Ω.energy / n) := by
    refine ge_of_tendsto hd ?_
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with x (hx : 0 < x) hx'
    have he := Ω.majorant_nonneg P hn hq hl hl' hx hx'
    rw [majorant,weight_real,Complex.norm_of_nonneg (angle_nonneg hl hl' hx.le (by linarith))] at he
    have h₀ : cost C 0 = 0 := by simp [cost]
    simp only [smul_eq_mul, zero_add, Complex.ofReal_zero, sub_zero, amplitude_one hl hl', norm_one,
      one_pow, Real.log_one, P.zero, Complex.zero_re, sub_self, angle_zero, h₀, zero_mul, add_zero]
    exact mul_nonneg (inv_nonneg.mpr hx.le) he
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hh := mul_nonneg hp hn'.le
  rw [add_mul, mul_assoc (clock l), sub_mul (2:ℝ), div_mul_cancel₀ _ hn'.ne'] at hh
  rw [RowLine.initial,Fintype.card_fin, Ω.line_energy]
  linarith

theorem deficit_le (hn : 0 < n) (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2) : Ω.line.deficit P ≤ (q C - 1)/4*π/n := by
  rw [RowLine.deficit]
  linarith [Ω.slope_lower P hn hq hl hl']

theorem energy_estimate (hn : 0 < n) (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2) :
    0 ≤ Ω.line.initial l - n * P.slope ∧ Ω.line.initial l - n * P.slope ≤ (q C - 1)/4*π/n := by
  refine ⟨sub_nonneg.mpr (Ω.slope_lower P hn hq hl hl'), ?_⟩
  have hh := Ω.line.deficit_nonneg P hn hq hl hl'
  unfold RowLine.deficit at hh
  linarith

end Quench.Potts.Vacuum
end
