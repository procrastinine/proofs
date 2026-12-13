module

public import Quench.Potts.BareProduct

/-!
# Two criteria for a low level and their common interior bound
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n : ℕ} {l : ℝ} {z : ℂ}

theorem stripSin_norm (z : ℂ) : ‖stripSin z‖ ≤ exp (π*|z.im|) := by
  refine (Vertical.sin_bound _).trans_eq ?_
  simp [abs_mul,abs_of_pos pi_pos]

omit [DecidableEq C] in
theorem correction_norm (hn : 0 < n) (hq : q C = (2*cos l)^2) (hz : z ∈ band) :
    ‖correction C n z‖ ≤ 1/(n:ℝ) * exp (π*|z.im|) := by
  have hq₁ : 0 ≤ (q C-1)/2 := by linarith [Inversion.one_le_q (C := C)]
  have hq₂ : (q C-1)/2 ≤ 2 := by linarith [Inversion.q_le hq]
  have he : 2*(n:ℝ) ≤ ‖(↑(2*(n:ℝ)):ℂ)+stripSin z‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re,Complex.ofReal_re]
    exact le_add_of_nonneg_right (stripSin_re hz)
  rw [correction,norm_mul,norm_div,Complex.norm_of_nonneg hq₁]
  refine le_trans (mul_le_mul hq₂ (div_le_div₀ (exp_pos _).le (stripSin_norm z) (by positivity) he)
    (by positivity) (by positivity)) ?_
  exact le_of_eq (by field_simp)

namespace RowLine

variable (L : RowLine C (finRotate n)) (P : Bulk l)

/-- Deficiency at the square-lattice centre. -/
def centreLoss := 1-‖L.reduced P (1/2)‖^2

/-- Use whichever of the two tests is smaller, including the inverse length. -/
def small := 1/(n:ℝ) + min (2 * L.deficit P / π) (L.centreLoss P)

theorem centreLoss_nonneg (hn : 0 < n) (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2) :
    0 ≤ L.centreLoss P := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _)
      (L.reduced_contracts P hn hq hl hl' centre_band))

theorem base_le_small (hn : 0 < n) (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2) :
    1/(n:ℝ) ≤ L.small P :=
  le_add_of_nonneg_right (le_min (div_nonneg (mul_nonneg (by norm_num)
    (L.deficit_nonneg P hn hq hl hl')) pi_pos.le) (L.centreLoss_nonneg P hn hq hl hl'))

theorem small_pos (hn : 0 < n) (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2) :
    0 < L.small P := lt_of_lt_of_le (by positivity) (L.base_le_small P hn hq hl hl')

theorem corrected_endpoint (hn : 0 < n) (hq : q C = (2*cos l)^2)
    (hl : 0 ≤ l) (hl' : l < π/2) (hz : z ∈ Pick.strip) :
    ‖1-L.correctedPair P z‖ ≤ 4 * (2 * L.deficit P / π) * exp (π*|z.im|) / sin (π*z.re) := by
  rw [L.corrected_reflect P hq hl hl' (band_of_open hz)]
  have hm : reflect z ∈ Pick.strip := by
    obtain ⟨ha,hb⟩ := hz
    simp [reflect,Pick.strip,ha,hb]
  have h := Pick.pair_distance (a := 1) (by simp)
    (L.reduced_contracts P hn hq hl hl' (band_of_open hz))
    (L.reduced_contracts P hn hq hl hl' (band_of_open hm))
  rw [star_one,one_mul,one_mul] at h
  refine h.trans ((add_le_add (L.reduced_julia P hn hq hl hl' hz)
    (L.reduced_julia P hn hq hl hl' hm)).trans_eq ?_)
  rw [show (reflect z).im = z.im by simp [reflect],
    show π*(reflect z).re = π-π*z.re by simp [reflect];ring,Real.sin_pi_sub]
  ring

theorem corrected_interior (hn : 0 < n) (hq : q C = (2*cos l)^2)
    (hl : 0 ≤ l) (hl' : l < π/2) (hz : z ∈ Pick.strip) :
    ‖1-L.correctedPair P z‖ ≤ 4 * L.small P * exp (π*|z.im|) / sin (π*z.re) := by
  have hs := Pick.strip_sine_pos hz
  have he : min (2 * L.deficit P / π) (L.centreLoss P) ≤ L.small P :=
    le_add_of_nonneg_left (by positivity)
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by norm_num)) (by positivity)) hs.le)
  rcases le_total (2 * L.deficit P / π) (L.centreLoss P) with h|h
  · rw [min_eq_left h]
    exact L.corrected_endpoint P hn hq hl hl' hz
  rw [min_eq_right h,L.corrected_reflect P hq hl hl' (band_of_open hz)]
  exact Pick.pair_centre (fun z hz => (L.reduced_diff P hn (band_of_open hz)).differentiableWithinAt)
    (fun z hz => L.reduced_contracts P hn hq hl hl' (band_of_open hz)) hz

theorem twice_interior (hn : 0 < n) (hq : q C = (2*cos l)^2)
    (hl : 0 ≤ l) (hl' : l < π/2) (hx : 1/4 ≤ z.re) (hx' : z.re ≤ 3/4)
    (hy : L.small P * exp (π*|z.im|) ≤ 1/2) :
    ‖L.twice P z - 1‖ ≤ 12 * (L.small P * exp (π*|z.im|)) := by
  have hz : z ∈ Pick.strip := ⟨by linarith,by linarith⟩
  have hb := band_of_open hz
  have hh := L.corrected_interior P hn hq hl hl' hz
  have hm : ‖L.correctedPair P z - 1‖ ≤ 8 * (L.small P * exp (π*|z.im|)) := by
    rw [norm_sub_rev]
    refine hh.trans ((div_le_iff₀ (Pick.strip_sine_pos hz)).mpr ?_)
    have := L.small_pos P hn hq hl hl'
    nlinarith [mul_le_mul_of_nonneg_left (Inversion.quarter_sin hx hx')
      (show 0 ≤ L.small P * exp (π*|z.im|) by positivity)]
  have hc := (correction_norm hn hq hb).trans (mul_le_mul_of_nonneg_right
    (L.base_le_small P hn hq hl hl') (exp_pos _).le)
  have ht : ‖2 * correction C n z‖ ≤ 2 * (L.small P * exp (π*|z.im|)) := by
    rw [norm_mul,show ‖(2:ℂ)‖ = 2 by simp]
    linarith
  have hr := Complex.norm_exp_sub_one_le (show ‖2 * correction C n z‖ ≤ 1 by linarith)
  have hd : ‖L.correctedPair P z‖ ≤ 1 := by
    rw [L.corrected_norm]
    exact pow_le_one₀ (norm_nonneg _) (L.reduced_contracts P hn hq hl hl' hb)
  have hr' := dist_triangle (L.twice P z) (L.correctedPair P z) 1
  simp only [dist_eq_norm] at hr'
  refine hr'.trans ?_
  rw [L.twice_pair P,← mul_sub_one, norm_mul]
  linarith [mul_le_of_le_one_left (norm_nonneg (Complex.exp (2*correction C n z)-1)) hd]

end RowLine

end Quench.Potts
end
