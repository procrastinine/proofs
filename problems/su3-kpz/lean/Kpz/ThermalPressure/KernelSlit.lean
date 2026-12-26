import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Two constants on a slit disc

A holomorphic function on a disc around `1` that is bounded by `B` on the
real radius to the left of the centre, and by a much larger `M` on the
whole disc, changes near the centre at a rate `B` times the square of
`log (M/B)`. The large bound enters only through its logarithm.

The proof substitutes `T = 1 + ρ ζ²`, which unfolds the slit disc onto a
disc in which the radius becomes the imaginary diameter, and applies the
three-lines theorem on the right half of that disc. The half disc is the
image of the strip `0 < Re s < 1` under `s ↦ i (q - 1)/(q + 1)` with
`q = exp (-i π s/2)`.
-/

noncomputable section

open Complex Set Metric Complex.HadamardThreeLines

namespace Kpz.ThermalPressure.Kernel

/-- The exponential that maps the strip `0 ≤ Re s ≤ 1` into the closed fourth quadrant. -/
def quarter (s : ℂ) : ℂ := Complex.exp (-(I * ((Real.pi/2 : ℝ) : ℂ) * s))

/-- The strip `0 < Re s < 1` mapped onto the right half of the unit disc. -/
def halfDisc (s : ℂ) : ℂ := I * (quarter s - 1) / (quarter s + 1)

lemma quarter_parts (s : ℂ) :
    (-(I * ((Real.pi/2 : ℝ) : ℂ) * s)).re = Real.pi/2 * s.im ∧
      (-(I * ((Real.pi/2 : ℝ) : ℂ) * s)).im = -(Real.pi/2 * s.re) := by
  constructor <;> simp [Complex.mul_re,Complex.mul_im]

lemma quarter_re {s : ℂ} (hs : s.re ∈ Icc (0:ℝ) 1) : 0 ≤ (quarter s).re := by
  rw [quarter,Complex.exp_re,(quarter_parts s).2,Real.cos_neg]
  refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_,?_⟩)
  · nlinarith [Real.pi_pos,hs.1]
  · nlinarith [Real.pi_pos,hs.2]

lemma quarter_ne {s : ℂ} (hs : s.re ∈ Icc (0:ℝ) 1) : quarter s + 1 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [Complex.add_re,Complex.one_re,Complex.zero_re] at this
  linarith [quarter_re hs]

lemma halfDisc_norm {s : ℂ} (hs : s.re ∈ Icc (0:ℝ) 1) : ‖halfDisc s‖ ≤ 1 := by
  have hn := quarter_ne hs
  rw [halfDisc,norm_div,norm_mul,Complex.norm_I,one_mul,div_le_one (norm_pos_iff.mpr hn)]
  have h₁ : ‖quarter s - 1‖^2 ≤ ‖quarter s + 1‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_sub,Complex.normSq_add]
    simp only [map_one,mul_one]
    linarith [quarter_re hs]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h₁

lemma halfDisc_left {s : ℂ} (hs : s.re = 0) : ∃ y : ℝ, |y| < 1 ∧ halfDisc s = I * y := by
  have hq : quarter s = (Real.exp (Real.pi/2 * s.im) : ℝ) := by
    rw [quarter,Complex.ofReal_exp]
    congr 1
    apply Complex.ext
    · rw [(quarter_parts s).1,Complex.ofReal_re]
    · rw [(quarter_parts s).2,Complex.ofReal_im,hs,mul_zero,neg_zero]
  set x := Real.exp (Real.pi/2 * s.im)
  have hx : 0 < x := Real.exp_pos _
  refine ⟨(x-1)/(x+1),?_,?_⟩
  · rw [abs_div,abs_of_pos (by linarith : 0 < x+1),div_lt_one (by linarith)]
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · rw [halfDisc,hq]
    have : (x:ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : x + 1 ≠ 0)
    push_cast
    field_simp

lemma halfDisc_onto {ζ : ℂ} (hre : 0 ≤ ζ.re) (hn : ‖ζ‖ ≤ 1/2) :
    ∃ s : ℂ, s.re ∈ Icc (0:ℝ) 1 ∧ halfDisc s = ζ ∧ s.re ≤ 3 * ‖ζ‖ := by
  have hi : ‖I‖ = 1 := Complex.norm_I
  have h₁ : I - ζ ≠ 0 := by
    intro h
    have := congrArg norm h
    rw [norm_zero] at this
    have := norm_sub_norm_le I ζ
    linarith
  have h₂ : I + ζ ≠ 0 := by
    intro h
    have := congrArg norm h
    rw [norm_zero] at this
    have := norm_sub_norm_le I (-ζ)
    rw [sub_neg_eq_add,norm_neg] at this
    linarith
  set w := (I + ζ)/(I - ζ) with hw
  have hw₀ : w ≠ 0 := div_ne_zero h₂ h₁
  have hsq : ζ.re^2 + ζ.im^2 ≤ 1/4 := by
    have := Complex.sq_norm ζ
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg ζ]
  have hd : 0 < Complex.normSq (I - ζ) := Complex.normSq_pos.mpr h₁
  have hre_w : w.re = (1 - ζ.re^2 - ζ.im^2) / Complex.normSq (I - ζ) := by
    rw [hw,Complex.div_re]
    simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.I_re,
      Complex.I_im]
    field_simp
    ring
  have him_w : w.im = -(2*ζ.re) / Complex.normSq (I - ζ) := by
    rw [hw,Complex.div_im]
    simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.I_re,
      Complex.I_im]
    field_simp
    ring
  have hwr : 0 < w.re := by rw [hre_w]; exact div_pos (by linarith) hd
  have hwi : w.im ≤ 0 := by rw [him_w]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
  have ha₁ : -(Real.pi/2) ≤ Complex.arg w := (abs_le.mp (abs_arg_le_pi_div_two_iff.mpr hwr.le)).1
  have ha₂ : Complex.arg w ≤ 0 := by
    rcases hwi.lt_or_eq with h | h
    · exact (arg_neg_iff.mpr h).le
    · exact (arg_eq_zero_iff.mpr ⟨hwr.le,h⟩).le
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let s : ℂ := ((2/Real.pi : ℝ) : ℂ) * (I * Complex.log w)
  have hs_re : s.re = -(2/Real.pi * Complex.arg w) := by
    simp [s,Complex.mul_re,Complex.log_im]
  have hq : quarter s = w := by
    rw [quarter]
    convert Complex.exp_log hw₀ using 2
    simp only [s]
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  refine ⟨s,⟨?_,?_⟩,?_,?_⟩
  · rw [hs_re]
    have := Real.pi_pos
    have : 2/Real.pi * Complex.arg w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) ha₂
    linarith
  · rw [hs_re]
    have hp := Real.pi_pos
    rw [neg_le,show -(1:ℝ) = 2/Real.pi * (-(Real.pi/2)) by field_simp]
    exact mul_le_mul_of_nonneg_left ha₁ (by positivity)
  · rw [halfDisc,hq,hw]
    have h₃ : (I + ζ)/(I - ζ) + 1 ≠ 0 := by
      rw [div_add_one h₁]
      refine div_ne_zero ?_ h₁
      rw [show I + ζ + (I - ζ) = 2 * I by ring]
      exact mul_ne_zero two_ne_zero Complex.I_ne_zero
    field_simp
    ring_nf
  · -- Jordan's inequality for the argument
    have hx : 0 ≤ -Complex.arg w := by linarith
    have hj := Real.mul_le_sin hx (by linarith)
    rw [Real.sin_neg,Complex.sin_arg] at hj
    have hnw : w.re ≤ ‖w‖ := Complex.re_le_norm w
    have h₄ : -(w.im / ‖w‖) ≤ -w.im / w.re := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_left (by linarith) hwr hnw
    have h₅ : -w.im / w.re = 2*ζ.re / (1 - ζ.re^2 - ζ.im^2) := by
      rw [hre_w,him_w]
      field_simp
    have h₆ : 2*ζ.re / (1 - ζ.re^2 - ζ.im^2) ≤ 3 * ‖ζ‖ := by
      rw [div_le_iff₀ (by linarith)]
      have := Complex.re_le_norm ζ
      nlinarith [norm_nonneg ζ]
    rw [hs_re]
    calc
      -(2/Real.pi * Complex.arg w) = 2/Real.pi * -Complex.arg w := by ring
      _ ≤ -(w.im / ‖w‖) := hj
      _ ≤ _ := h₄.trans (h₅.le.trans h₆)

section Rate
variable {G : ℂ → ℂ} {r M B : ℝ}

/-- The three-lines bound on the half disc, read on the slit disc. -/
theorem slit_bound (hr : 0 < r) (hd : DifferentiableOn ℂ G (ball 1 r))
    (hM : ∀ T ∈ ball (1:ℂ) r, ‖G T‖ ≤ M) (hb : ∀ t : ℝ, 1 - r < t → t ≤ 1 → ‖G t‖ ≤ B)
    {s : ℂ} (hs : s.re ∈ Icc (0:ℝ) 1) :
    ‖G (1 + ((r/2:ℝ):ℂ) * halfDisc s ^ 2)‖ ≤ B ^ (1 - s.re) * M ^ s.re := by
  set ρ : ℂ := ((r/2:ℝ):ℂ)
  set h : ℂ → ℂ := fun s => G (1 + ρ * halfDisc s ^ 2)
  have hin {s : ℂ} (hs : s.re ∈ Icc (0:ℝ) 1) : 1 + ρ * halfDisc s ^ 2 ∈ ball (1:ℂ) r := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (by positivity)]
    have h₁ := halfDisc_norm hs
    calc r/2 * ‖halfDisc s‖^2 ≤ r/2 * 1 := by
          gcongr; exact pow_le_one₀ (norm_nonneg _) h₁
      _ < r := by linarith
  have hcl : closure (verticalStrip 0 1) ⊆ verticalClosedStrip 0 1 :=
    closure_minimal (fun z hz => Ioo_subset_Icc_self hz) (isClosed_Icc.preimage continuous_re)
  have hdiff : DifferentiableOn ℂ h (verticalClosedStrip 0 1) := by
    intro z hz
    have hn := quarter_ne hz
    have hq : DifferentiableAt ℂ quarter z := by unfold quarter; fun_prop
    have hh : DifferentiableAt ℂ halfDisc z := by
      unfold halfDisc
      exact ((differentiableAt_const _).mul (hq.sub_const 1)).div (hq.add_const 1) hn
    exact (((hd _ (hin hz)).differentiableAt (isOpen_ball.mem_nhds (hin hz))).comp z
      ((differentiableAt_const _).add ((differentiableAt_const _).mul (hh.pow 2)))).differentiableWithinAt
  have hdc : DiffContOnCl ℂ h (verticalStrip 0 1) := (hdiff.mono hcl).diffContOnCl
  have hbdd : BddAbove ((norm ∘ h) '' verticalClosedStrip 0 1) :=
    ⟨M,by rintro _ ⟨z,hz,rfl⟩; exact hM _ (hin hz)⟩
  refine Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' h hs hdc hbdd
    ?_ ?_
  · intro z hz
    have hz0 : z.re = 0 := hz
    obtain ⟨y,hy,he⟩ := halfDisc_left hz0
    have hreal : 1 + ρ * halfDisc z ^ 2 = ((1 - r/2 * y^2 : ℝ) : ℂ) := by
      rw [he]; simp only [ρ]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    change ‖G (1 + ρ * halfDisc z ^ 2)‖ ≤ B
    rw [hreal]
    have hy2 : y^2 < 1 := (sq_lt_one_iff_abs_lt_one y).mpr hy
    refine hb _ ?_ ?_
    · nlinarith
    · nlinarith [sq_nonneg y]
  · intro z hz
    have hz1 : z.re = 1 := hz
    exact hM _ (hin (by rw [hz1]; exact ⟨zero_le_one,le_rfl⟩))

/-- A holomorphic function on a disc around `1`, bounded by `B` on the real radius to the
left of the centre and by `M` on the disc, changes near the centre at the rate
`B (1 + log (M/B))² / r`. -/
theorem slit_rate (hr : 0 < r) (hB : 0 < B) (hBM : B ≤ M) (hd : DifferentiableOn ℂ G (ball 1 r))
    (hM : ∀ T ∈ ball (1:ℂ) r, ‖G T‖ ≤ M) (hb : ∀ t : ℝ, 1 - r < t → t ≤ 1 → ‖G t‖ ≤ B)
    {T : ℂ} (hT : ‖T - 1‖ < r / (18 * (1 + Real.log (M/B))^2)) :
    ‖G T - G 1‖ ≤ 108 * B * (1 + Real.log (M/B))^2 * ‖T - 1‖ / r := by
  set κ := 1 + Real.log (M/B) with hκdef
  have hκ : 1 ≤ κ := le_add_of_nonneg_right (Real.log_nonneg ((one_le_div hB).mpr hBM))
  set R₁ := r / (18 * κ^2) with hR₁def
  have hR₁ : 0 < R₁ := by positivity
  have hR₁r : R₁ ≤ r := by
    rw [hR₁def,div_le_iff₀ (by positivity)]
    have : 1 ≤ κ^2 := one_le_pow₀ hκ
    nlinarith
  have hM0 : 0 < M := hB.trans_le hBM
  have hsmall : ∀ T ∈ ball (1:ℂ) R₁, ‖G T‖ ≤ Real.exp 1 * B := by
    intro T hT
    rw [mem_ball,dist_eq_norm] at hT
    have hρ : ((r/2:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    obtain ⟨ζ₀,hζ₀⟩ := IsAlgClosed.exists_pow_nat_eq ((T - 1) / ((r/2:ℝ):ℂ)) two_pos
    obtain ⟨ζ,hζre,hζsq⟩ : ∃ ζ : ℂ, 0 ≤ ζ.re ∧ ζ^2 = (T-1)/((r/2:ℝ):ℂ) := by
      rcases le_total 0 ζ₀.re with h | h
      · exact ⟨ζ₀,h,hζ₀⟩
      · exact ⟨-ζ₀,by simpa using h,by rw [neg_sq]; exact hζ₀⟩
    have hTeq : T = 1 + ((r/2:ℝ):ℂ) * ζ^2 := by rw [hζsq]; field_simp; ring
    have hnorm : ‖ζ‖^2 = ‖T - 1‖ / (r/2) := by
      rw [← norm_pow,hζsq,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    have hζ : ‖ζ‖ < 1/(3*κ) := by
      have h₁ : ‖ζ‖^2 < (1/(3*κ))^2 := by
        rw [hnorm,div_lt_iff₀ (by positivity)]
        calc ‖T - 1‖ < R₁ := hT
          _ = (1/(3*κ))^2 * (r/2) := by rw [hR₁def]; field_simp; ring
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h₁
    have hζ' : ‖ζ‖ ≤ 1/2 := by
      refine hζ.le.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    obtain ⟨s,hs,hsz,hsre⟩ := halfDisc_onto hζre hζ'
    have h₁ := slit_bound hr hd hM hb hs
    rw [hsz,← hTeq] at h₁
    refine h₁.trans ?_
    have hl : 0 ≤ Real.log (M/B) := Real.log_nonneg ((one_le_div hB).mpr hBM)
    have hsl : Real.log (M/B) * s.re ≤ 1 := by
      have h₂ : s.re ≤ 1/κ := by
        refine hsre.trans ?_
        have := mul_lt_mul_of_pos_left hζ (by norm_num : (0:ℝ) < 3)
        rw [show 3 * (1/(3*κ)) = 1/κ by field_simp] at this
        exact this.le
      calc Real.log (M/B) * s.re ≤ κ * (1/κ) := by
            refine mul_le_mul (by linarith) h₂ hs.1 (by linarith)
        _ = 1 := by field_simp
    calc B ^ (1 - s.re) * M ^ s.re = B * (M/B) ^ s.re := by
          rw [Real.rpow_sub hB,Real.rpow_one,Real.div_rpow hM0.le hB.le]
          field_simp
      _ = B * Real.exp (Real.log (M/B) * s.re) := by rw [Real.rpow_def_of_pos (div_pos hM0 hB)]
      _ ≤ B * Real.exp 1 := by gcongr
      _ = Real.exp 1 * B := mul_comm _ _
  have h₁ : ‖G 1‖ ≤ Real.exp 1 * B := hsmall 1 (mem_ball_self hR₁)
  have hmaps : MapsTo G (ball (1:ℂ) R₁) (closedBall (G 1) (2 * Real.exp 1 * B)) := by
    intro T hT
    rw [mem_closedBall,dist_eq_norm]
    have := norm_sub_le (G T) (G 1)
    linarith [hsmall T hT]
  have hT' : T ∈ ball (1:ℂ) R₁ := by rw [mem_ball,dist_eq_norm]; exact hT
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd.mono (ball_subset_ball hR₁r))
    hmaps hT'
  rw [dist_eq_norm,dist_eq_norm] at hs
  refine hs.trans ?_
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  rw [hR₁def,div_div_eq_mul_div,div_mul_eq_mul_div]
  rw [div_le_div_iff_of_pos_right hr]
  have : 0 ≤ B * κ^2 * ‖T - 1‖ := by positivity
  nlinarith

end Rate

end Kpz.ThermalPressure.Kernel
