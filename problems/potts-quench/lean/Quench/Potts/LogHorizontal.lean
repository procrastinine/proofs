module

public import Quench.Potts.Analytic.HalfDisc
public import Quench.Potts.LogSeam

/-!
# Horizontal control of the eigenvalue logarithm
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.RowLine.LogRow

open Real Set

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n : ℕ} {l Y : ℝ}
  {L : RowLine C (finRotate n)} {P : Bulk l} {z : ℂ}

variable (R : L.LogRow P Y)

open Metric

theorem re_le (hz : z ∈ tube Y) (hb : z ∈ band) : (R.g z).re ≤ 1 := by
  have hu := pow_le_one₀ (norm_nonneg _)
    (L.reduced_contracts P R.H.length R.H.count R.H.ang R.H.acute hb) (n := 2)
  have hv : ‖correction C n z‖ ≤ 1/64 :=
    (correction_norm R.H.length R.H.count hb).trans
      ((mul_le_mul_of_nonneg_right (L.base_le_small P R.H.length R.H.count R.H.ang R.H.acute)
        (exp_pos _).le).trans (R.H.radius (window_im hz).le))
  apply exp_le_exp.mp
  rw [← Complex.norm_exp,R.value _ hz,L.twice_pair P,norm_mul,L.corrected_norm P,
    Complex.norm_exp]
  refine (mul_le_of_le_one_left (exp_pos _).le hu).trans (exp_le_exp.mpr ?_)
  rw [two_mul,Complex.add_re]
  linarith [Complex.re_le_norm (correction C n z)]

theorem disc_mem {c w : ℂ} (hc : c.re = 1/2) (hy : |c.im| + 1/2 ≤ Y)
    (hw : w ∈ ball c (1/2)) : w ∈ tube Y ∧ w ∈ band := by
  rw [mem_ball,dist_eq_norm] at hw
  have hr := abs_lt.mp ((Complex.abs_re_le_norm (w-c)).trans_lt hw)
  have hi := abs_lt.mp ((Complex.abs_im_le_norm (w-c)).trans_lt hw)
  rw [Complex.sub_re] at hr
  rw [Complex.sub_im] at hi
  have := le_abs_self c.im
  have := neg_le_abs c.im
  exact ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,by constructor <;> linarith⟩

theorem horizontal (hy : |z.im| + 1/2 ≤ Y) :
    min z.re (1-z.re) * ‖R.g z‖ ≤ 4 := by
  let c : ℂ := ⟨1/2,z.im⟩
  have hm : c ∈ middle Y := ⟨by norm_num [c],by norm_num [c],abs_lt.mp (by dsimp [c];linarith)⟩
  have hc : ‖R.g c‖ ≤ 1 := (R.centre_bound hm).trans (by
    have := R.H.radius (middle_mem hm).2.2
    linarith)
  have he : dist z c = |z.re-1/2| := by
    rw [dist_eq_norm,show z-c = ((z.re-1/2:ℝ):ℂ) by apply Complex.ext <;> simp [c],Complex.norm_real,Real.norm_eq_abs]
  have hl : 1-2*dist z c = 2*min z.re (1-z.re) := by
    rw [he]
    rcases le_total z.re (1/2) with h|h
    · rw [abs_of_nonpos (by linarith),min_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith),min_eq_right (by linarith)]; ring
  rcases lt_or_ge (dist z c) (1/2) with hz|hz
  · let f : ℂ → ℂ := fun w => 2 - R.g w
    have hd : DifferentiableOn ℂ f (ball c (1/2)) := by
      exact (differentiableOn_const (2:ℂ)).sub (R.analytic.differentiableOn.mono
        (fun _ hw => (disc_mem (c := c) rfl hy hw).1))
    have hf : ∀ w ∈ ball c (1/2), f w ∈ Pick.right := by
      intro w hw
      obtain ⟨hw',hw''⟩ := disc_mem (c := c) rfl hy hw
      change 0 < (2-R.g w).re
      rw [Complex.sub_re]
      norm_num
      linarith [R.re_le hw' hw'']
    have hu : ‖f c‖ ≤ 3 := (norm_sub_le _ _).trans (by norm_num;linarith)
    have hv := Pick.half_disc hd hf hu (mem_ball.mpr hz)
    have hw : ‖R.g z‖ ≤ ‖f z‖ + 2 := by
      have := norm_sub_norm_le (R.g z) 2
      rw [norm_sub_rev] at this
      simp only [Complex.norm_ofNat] at this
      unfold f
      linarith
    have := mul_le_mul_of_nonneg_left hw (by linarith : 0 ≤ 1-2*dist z c)
    rw [hl] at this hv
    linarith [dist_nonneg (x := z) (y := c)]
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg _)).trans (by norm_num)

end Quench.Potts.RowLine.LogRow
end
