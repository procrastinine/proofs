module

public import Quench.Potts.StripLog

/-!
# Reflection and the exact endpoint derivative of the logarithm
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.RowLine

open Real Set

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n : ℕ} {l Y : ℝ}
  {L : RowLine C (finRotate n)} {P : Bulk l} {z : ℂ}

theorem twice_reflect (L : RowLine C (finRotate n)) (P : Bulk l)
    (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2) (hz : z ∈ band) :
    L.twice P (reflect z) = star (L.twice P z) := by
  have he : reflect (reflect z) = z := by simp [reflect]
  rw [L.twice_pair P, L.twice_pair P, L.corrected_reflect P hq hl hl' (reflect_band hz),
    L.corrected_reflect P hq hl hl' hz,he,correction_reflect,
    star_mul,star_mul,star_star,Complex.star_def,← Complex.exp_conj,map_mul,map_ofNat]
  ring

theorem middle_mem (hz : z ∈ middle Y) : 1/4 ≤ z.re ∧ z.re ≤ 3/4 ∧ |z.im| ≤ Y :=
  ⟨hz.1,hz.2.1,(abs_lt.mpr hz.2.2).le⟩

theorem tube_zero (h : 0 < Y) : (0:ℂ) ∈ tube Y := by
  exact window_le le_rfl (by norm_num) (window_zero h)

theorem tube_one (h : 0 < Y) : (1:ℂ) ∈ tube Y := by
  simpa [reflect,tube] using window_mirror (tube_zero h)

namespace LogRow

variable (R : L.LogRow P Y)

include R in
theorem middle_slit (hz : z ∈ middle Y) : L.twice P z ∈ Complex.slitPlane := by
  obtain ⟨ha,hb,hc⟩ := middle_mem hz
  exact Branch.slit ((R.H.middle ha hb hc).trans (by norm_num))

theorem middle_eq (hz : z ∈ middle Y) : R.g z = Complex.log (L.twice P z) := by
  refine Branch.unique (middle_convex (Y := Y)).isPreconnected
    (R.analytic.continuousOn.mono middle_sub) (g := fun x => Complex.log (L.twice P x))
    (fun x hx => (((L.twice_analytic P R.H.extend (window_wide (middle_sub hx))).clog
      (R.middle_slit hx)).continuousAt).continuousWithinAt)
    (fun x hx => (R.value x (middle_sub hx)).trans (Complex.exp_log
      (R.H.twice_ne (middle_sub hx))).symm) (middle_centre R.H.height) R.centre hz

theorem centre_bound (hz : z ∈ middle Y) :
    ‖R.g z‖ ≤ 18 * (L.small P * exp (π*|z.im|)) := by
  obtain ⟨ha,hb,hc⟩ := middle_mem hz
  rw [R.middle_eq hz]
  refine (Branch.norm ((R.H.middle ha hb hc).trans (by norm_num))).trans ?_
  linarith [L.twice_interior P R.H.length R.H.count R.H.ang R.H.acute
    ha hb ((R.H.radius hc).trans (by norm_num))]

theorem real_centre : R.g (1/2) = star (R.g (1/2)) := by
  have h := L.twice_reflect P R.H.count R.H.ang R.H.acute centre_band
  rw [show reflect (1/2) = 1/2 by simp [reflect];ring] at h
  rw [R.centre,Complex.star_def, ← Complex.log_conj _
    (Complex.slitPlane_arg_ne_pi (R.middle_slit (middle_centre R.H.height)))]
  exact congrArg Complex.log h

theorem mirror (hz : z ∈ tube Y) (hb : z ∈ band) : R.g z = star (R.g (reflect z)) := by
  have hu : Convex ℝ (tube Y ∩ band) :=
    window_convex.inter ((convex_halfSpace_ge Complex.reLm.isLinear _).inter
      (convex_halfSpace_le Complex.reLm.isLinear _))
  have he : ContinuousOn (fun w => star (R.g (reflect w))) (tube Y ∩ band) := by
    have hm : Continuous reflect := by unfold reflect;fun_prop
    exact (R.analytic.continuousOn.comp (hm.continuousOn (s := tube Y ∩ band))
      (fun _ h => window_mirror h.1)).star
  have hh : (1/2:ℂ) ∈ tube Y ∩ band := ⟨middle_sub (middle_centre R.H.height),centre_band⟩
  refine Branch.unique hu.isPreconnected (R.analytic.continuousOn.mono inter_subset_left)
    he ?_ hh ?_ ⟨hz,hb⟩
  · intro w hw
    rw [R.value w hw.1, Complex.star_def, Complex.exp_conj,R.value _ (window_mirror hw.1),
      L.twice_reflect P R.H.count R.H.ang R.H.acute hw.2]
    exact (star_star _).symm
  · rw [show reflect (1/2) = 1/2 by simp [reflect];ring]
    exact R.real_centre

omit [Nonempty C] in
theorem value_zero : Complex.exp (R.g 0) =
    L.value ((shift (finRotate n)).map Complex.ofReal) := by
  rw [R.value _ (tube_zero R.H.height),twice,L.bare_zero P R.H.ang R.H.acute,one_pow,mul_one]

theorem zero_re : (R.g 0).re = 0 := by
  have h := congrArg norm R.value_zero
  rw [Complex.norm_exp,L.shift_norm,Real.exp_eq_one_iff] at h
  exact h

theorem endpoint_pair : R.g 0 + R.g 1 = 0 := by
  have h := R.mirror (tube_zero R.H.height) (band_of_left rfl)
  rw [show reflect 0 = 1 by simp [reflect]] at h
  have he : R.g 1 = star (R.g 0) := by rw [h,star_star]
  rw [he]
  apply Complex.ext <;> simp [R.zero_re]

omit [Nonempty C] in
theorem endpoint_deriv : HasDerivAt R.g (-(↑(π * L.rate P : ℝ):ℂ)) 0 := by
  have hm := tube_zero R.H.height
  have hd := (R.analytic _ hm).differentiableAt.hasDerivAt
  have he := (hd.cexp.congr_of_eventuallyEq (f₁ := L.twice P)
    (by filter_upwards [window_open.mem_nhds hm] with z hz using (R.value z hz).symm)).unique
      (L.twice_deriv P R.H.ang R.H.acute)
  rw [← R.value 0 hm,mul_comm] at he
  rw [← mul_right_cancel₀ (Complex.exp_ne_zero _) he]
  exact hd

end LogRow

end Quench.Potts.RowLine
end
