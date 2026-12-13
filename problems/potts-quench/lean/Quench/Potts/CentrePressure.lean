module

public import Quench.Potts.BandJulia
public import Quench.Potts.RingBulk
public import Quench.Potts.CentreSaturation

/-!
# The square lattice pressure and the normalized vacuum at the centre
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {l : ℝ} {n : ℕ}

theorem centre_strip : (1/2:ℂ) ∈ Inversion.strip := by
  norm_num [Inversion.strip]

theorem centre_band : (1/2:ℂ) ∈ band := by norm_num [band]

theorem Vacuum.entire_centre (Ω : Vacuum (finRotate n) C) (hl : 0 ≤ l) (hl' : l < π/2) :
    Ω.line.entireValue l (1/2) ≠ 0 := by
  rw [Ω.line.entire_eq hl hl' centre_strip]
  refine mul_ne_zero (pow_ne_zero _ (amplitude_ne hl hl' centre_strip)) ?_
  have h := angle_nonneg hl hl' (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
  have he : Inversion.weight l (1/2) = (angle l (1/2) : ℂ) := by
    simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
      Inversion.weight_real l (1/2)
  rw [he, Ω.line_growth h]
  exact Complex.ofReal_ne_zero.mpr (Ω.growth_positive h).ne'

theorem correction_centre (C : Type*) [Fintype C] (n : ℕ) :
    (correction C n (1/2)).re = (q C-1)/2 / (2*n+1) := by
  have he : stripSin (1/2) = 1 := by
    simp only [stripSin,← mul_div_assoc,mul_one]
    exact_mod_cast Real.sin_pi_div_two
  rw [correction,he,← mul_div_assoc,mul_one]
  rw [show (↑(2*(n:ℝ)):ℂ)+1 = ↑(2*(n:ℝ)+1) by push_cast; rfl, ← Complex.ofReal_div, Complex.ofReal_re]

theorem correction_centre_limit (C : Type*) [Fintype C] :
    Tendsto (fun n : ℕ => (correction C n (1/2)).re / n) atTop (𝓝 0) := by
  simp only [correction_centre]
  exact (tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n : ℕ =>
    show (n:ℝ) ≤ 2*n+1 by linarith [Nat.cast_nonneg (α := ℝ) n]) tendsto_natCast_atTop_atTop)).div_atTop
      tendsto_natCast_atTop_atTop

namespace Bulk

/-- The sole scalar pressure input, with the overall row normalization included. -/
def Matches (P : Bulk l) (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] : Prop :=
  Tendsto (fun n : ℕ => log ‖(ringVacuum C n).line.entireValue l (1/2)‖ / n)
    atTop (𝓝 (P.φ (1/2)).re)

variable (P : Bulk l)

theorem centre_limit (hl : 0 ≤ l) (hl' : l < π/2) (h : P.Matches C) :
    Tendsto (fun n : ℕ => log ‖(ringVacuum C n).line.reduced P (1/2)‖ / n)
      atTop (𝓝 0) := by
  unfold Matches at h
  have he := (h.sub_const (P.φ (1/2)).re).sub (correction_centre_limit C)
  rw [sub_self,sub_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [RowLine.reduced_norm, Real.log_mul
    (norm_ne_zero_iff.mpr ((ringVacuum C n).entire_centre hl hl')) (Real.exp_pos _).ne',
    Real.log_exp]
  field_simp
  ring

end Bulk

theorem Vacuum.reduced_centre (Ω : Vacuum (finRotate n) C) (P : Bulk l)
    (hl : 0 ≤ l) (hl' : l < π/2) : Ω.line.reduced P (1/2) ≠ 0 :=
  mul_ne_zero (Ω.entire_centre hl hl') (Complex.exp_ne_zero _)

/-- The discs used to propagate the pressure comparison all stay inside the band. -/
theorem centre_disc {x : ℝ} (hx : 0 < x) (hx' : x < 1/2) :
    Metric.closedBall (1/2:ℂ) (dist (x:ℂ) (1/2)) ⊆ band := by
  intro z hz
  have h := Metric.mem_closedBall.mp hz
  rw [dist_eq_norm, dist_eq_norm] at h
  have he : ‖(x:ℂ) - 1/2‖ = 1/2 - x := by
    rw [show (x:ℂ) - 1/2 = ↑(x-1/2:ℝ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hx')]
    ring
  rw [he] at h
  have hb := (Complex.abs_re_le_norm _).trans h
  rw [Complex.sub_re, show (1/2:ℂ).re = 1/2 by norm_num] at hb
  obtain ⟨ha,hc⟩ := abs_le.mp hb
  constructor <;> linarith

end Quench.Potts
end
