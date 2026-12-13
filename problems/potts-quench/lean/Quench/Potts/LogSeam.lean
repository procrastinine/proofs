module

public import Quench.Potts.LogSymmetry

/-!
# The logarithm has a fourth-order error under translation by one
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.RowLine

open Real Set

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n : ℕ} {l Y : ℝ}
  {L : RowLine C (finRotate n)} {P : Bulk l} {z : ℂ}

theorem side_left (hz : z ∈ side Y) : z ∈ tube Y :=
  window_le le_rfl (by norm_num) hz

theorem side_right (hz : z ∈ side Y) : z+1 ∈ tube Y := by
  obtain ⟨ha,hb,hc,hd⟩ := hz
  simp only [tube,window,mem_ofPred_eq,Complex.add_re, Complex.add_im,Complex.one_re,
    Complex.one_im,add_zero]
  exact ⟨by linarith,by linarith,hc,hd⟩

theorem side_re (hz : z ∈ side Y) : |z.re| ≤ 1/4 := abs_le.mpr ⟨hz.1.le,hz.2.1.le⟩

theorem seam_zero (L : RowLine C (finRotate n)) (P : Bulk l)
    (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2) : L.seam P 0 = 1 := by
  have h := L.bare_reflection P hq hl hl' (band_of_left (z := 0) rfl)
  rw [show reflect 0 = 1 by simp [reflect], L.bare_zero P hl hl',star_one,mul_one] at h
  rw [seam,zero_add,h,L.bare_zero P hl hl',mul_one,L.shift_inverse_value]

namespace LogRow

variable (R : L.LogRow P Y)

include R in
theorem seam_small (hz : z ∈ side Y) : ‖L.seam P z-1‖ ≤ 1/2 :=
  (R.H.edge (side_re hz) (window_im hz).le).trans (by norm_num)

omit [Nonempty C] in
include R in
theorem seam_continuous : ContinuousOn (L.seam P) (side Y) := by
  intro w hw
  refine ContinuousAt.continuousWithinAt ?_
  exact (continuousAt_const.mul (L.bare_analytic P R.H.extend
    (window_wide (side_left hw))).continuousAt).mul
      ((L.bare_analytic P R.H.extend (window_wide (side_right hw))).continuousAt.comp (f := fun w => w+1)
        (continuousAt_id.add continuousAt_const))

theorem seam_eq (hz : z ∈ side Y) :
    R.g z + R.g (z+1) = 2 * Complex.log (L.seam P z) := by
  have h₁ : ContinuousOn (fun w => R.g w + R.g (w+1)) (side Y) :=
    (R.analytic.continuousOn.mono (fun _ h => side_left h)).add
      (R.analytic.continuousOn.comp (f := fun w => w+1) (by fun_prop) (fun _ h => side_right h))
  have h₂ : ContinuousOn (fun w => 2 * Complex.log (L.seam P w)) (side Y) :=
    continuousOn_const.mul (R.seam_continuous.clog (fun _ h => Branch.slit (R.seam_small h)))
  refine Branch.unique (U := side Y) window_convex.isPreconnected h₁ h₂
    ?_ (window_zero R.H.height) ?_ hz
  · intro w hw
    have hn := R.H.seam_ne (side_re hw) (window_im hw).le
    rw [Complex.exp_add,R.value _ (side_left hw),R.value _ (side_right hw),
      L.twice_seam P,two_mul,Complex.exp_add,Complex.exp_log hn,sq]
  · rw [zero_add,R.endpoint_pair,L.seam_zero P R.H.count R.H.ang R.H.acute,
      Complex.log_one,mul_zero]

theorem seam_bound (hz : z ∈ side Y) :
    ‖R.g z + R.g (z+1)‖ ≤ 9 * (8 * exp (π*|z.im|) / n)^4 := by
  rw [R.seam_eq hz,norm_mul,show ‖(2:ℂ)‖ = 2 by simp]
  linarith [Branch.norm (R.seam_small hz),L.seam_bound P R.H.extend R.H.length
    R.H.count R.H.ang R.H.acute (side_re hz)]

end LogRow

end Quench.Potts.RowLine
end
