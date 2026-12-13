module

public import Quench.Potts.Pressure.PressureWeight

/-!
# The sign of the horizontal derivative on the middle line
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Pressure

open Real Set

variable {l ε : ℝ} {P : Bulk l} {z : ℂ}

theorem cell_diff (l : ℝ) (b : Bool) : Differentiable ℂ (cell l b) := by
  have h := amplitude_diff l
  unfold cell bead
  fun_prop

theorem cell_mirror (l : ℝ) (b : Bool) (w : ℂ) : cell l b (reflect w) = star (cell l b w) := by
  cases b <;> simp [cell,bead_symmetric]

theorem factor_mirror (P : Bulk l) (b : Bool) {w : ℂ} (hw : w ∈ band) :
    factor P 0 (reflect w) b = factor P 0 w b := by
  rw [factor,cell_mirror,norm_star,multiplier,P.symmetry w hw,Complex.star_def,
    Complex.conj_re,factor,multiplier,zero_mul,zero_mul]

theorem centre_band_of_re (hz : z.re = 1/2) : z ∈ band := by norm_num [band,hz]

theorem factor_continuous_band (P : Bulk l) (ε : ℝ) (b : Bool) (hz : z ∈ band) :
    ContinuousAt (fun w => factor P ε w b) z := by
  have hh := (P.diff _ hz).continuousAt
  have hb : Continuous barrier := by unfold barrier;fun_prop
  have hc := (cell_diff l b z).continuousAt
  unfold factor multiplier
  fun_prop

theorem factor_continuous (P : Bulk l) (ε : ℝ) (b : Bool) (hz : z.re = 1/2) :
    ContinuousAt (fun w => factor P ε w b) z :=
  factor_continuous_band P ε b (centre_band_of_re hz)

theorem normal_diff (P : Bulk l) (b : Bool) (hl : 0 ≤ l) (hl' : l < π/2)
    (hz : z.re = 1/2) :
    DifferentiableAt ℝ (fun t : ℝ => factor P 0 (z+t) b) 0 := by
  obtain ⟨v,hv,he⟩ := cell_pos hl hl' hz b
  have hc : cell l b z ≠ 0 := he.symm ▸ Complex.ofReal_ne_zero.mpr hv.ne'
  have ht : DifferentiableAt ℝ (fun t : ℝ => z+t) 0 := by fun_prop
  have ha := ((cell_diff l b z).real_of_complex.norm ℝ hc)
  have hd := (P.diff z (centre_band_of_re hz)).real_of_complex
  have hu : DifferentiableAt ℝ (fun w => (P.φ w).re) z :=
    Complex.reCLM.differentiableAt.comp z hd
  have h : DifferentiableAt ℝ (fun w => factor P 0 w b) z := by
    simp only [factor,multiplier,zero_mul,zero_sub]
    exact ha.mul hu.neg.exp
  have h' : DifferentiableAt ℝ (fun w => factor P 0 w b) (z+((0:ℝ):ℂ)) := by simpa using h
  exact h'.comp (f := fun t : ℝ => z+t) 0 ht

theorem normal_zero (P : Bulk l) (b : Bool) (hl : 0 ≤ l) (hl' : l < π/2)
    (hz : z.re = 1/2) :
    HasDerivAt (fun t : ℝ => factor P 0 (z+t) b) 0 0 := by
  let f (t : ℝ) := factor P 0 (z+t) b
  have hd : HasDerivAt f (deriv f 0) 0 := (normal_diff P b hl hl' hz).hasDerivAt
  have he : (fun t => f (-t)) =ᶠ[𝓝 0] f := by
    filter_upwards [Ioo_mem_nhds (by norm_num : -(1/2:ℝ) < 0) (by norm_num : (0:ℝ) < 1/2)]
      with t ht
    have hw : z+t ∈ band := by
      rw [band,Set.mem_preimage,Complex.add_re,Complex.ofReal_re,hz,Set.mem_Icc]
      constructor <;> linarith [ht.1,ht.2]
    have hr : reflect (z+t) = z+ ↑(-t:ℝ) := by
      apply Complex.ext <;> simp [reflect,hz];ring
    exact (congrArg (fun w => factor P 0 w b) hr.symm).trans (factor_mirror P b hw)
  have h₁ : HasDerivAt (fun t => f (-t)) (deriv f 0 * -1) 0 := by
    have h := (show HasDerivAt f (deriv f 0) (-0) by simpa using hd).comp
      (h := fun t => -t) 0 (hasDerivAt_id' (0:ℝ)).neg
    exact h
  have hu := hd.unique (h₁.congr_of_eventuallyEq he.symm)
  rw [show deriv f 0 = 0 by linarith] at hd
  exact hd

theorem outward (P : Bulk l) (b : Bool) (hl : 0 ≤ l) (hl' : l < π/2)
    (hε : 0 < ε) (hz : z.re = 1/2) :
    ∀ᶠ t : ℝ in 𝓝[<] 0, factor P ε (z+t) b < factor P ε z b := by
  let f (t : ℝ) := ε * (barrier (z+t)).re
  have hd : HasDerivAt f (ε/2) 0 := by
    have he : f = fun t => ε*(1+(z.re+t)+(z.im^2-(z.re+t)^2)/2) := by
      funext t
      simp [f,barrier_re]
    rw [he]
    convert ((((hasDerivAt_id' (0:ℝ)).const_add z.re).const_add 1).add
      (((((hasDerivAt_id' (0:ℝ)).const_add z.re).pow 2).const_sub (z.im^2)).div_const 2)).const_mul ε using 1
    rw [hz]
    norm_num
    ring
  have he : (fun t : ℝ => factor P ε (z+t) b) =
      fun t : ℝ => factor P 0 (z+t) b * exp (f t) := by
    funext t
    simp only [factor,multiplier,zero_mul,zero_sub,f,mul_assoc,← exp_add]
    rw [sub_eq_neg_add]
  have hh := (normal_zero P b hl hl' hz).mul hd.exp
  change HasDerivAt (fun t : ℝ => factor P 0 (z+t) b * exp (f t)) _ 0 at hh
  rw [← he,zero_mul,zero_add,Complex.ofReal_zero,add_zero] at hh
  have hp := factor_pos P 0 hl hl' hz b
  have ht := (hh.tendsto_slope_zero.mono_left (nhdsLT_le_nhdsNE 0)).eventually
    (lt_mem_nhds (by positivity))
  filter_upwards [ht,self_mem_nhdsWithin] with t h (hnt : t < 0)
  simp only [zero_add,Complex.ofReal_zero,add_zero,smul_eq_mul] at h
  exact sub_neg.mp (neg_of_mul_pos_right h (inv_nonpos.mpr hnt.le))

end Quench.Potts.Pressure
end
