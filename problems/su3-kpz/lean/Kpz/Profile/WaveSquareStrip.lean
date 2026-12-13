module

public import Kpz.Profile.WaveSquareAnnulus
public import Kpz.Profile.WaveSquareAngular
public import Mathlib.Analysis.Complex.Hadamard

/-!
# Interpolating the mean trace on a thin angular strip

Hadamard's theorem is applied along simultaneous angular shifts.
Starting with a bound on the real torus, this controls the trace on
a strip whose width is the reciprocal of the side times its logarithm.
The Schwarz lemma then bounds the oscillation on real angular squares.
-/

@[expose] public section

noncomputable section

open Real Set Metric Complex.HadamardThreeLines

namespace Kpz.Profile.UniformColour.Certificate.Square.Angular

variable {F : ℂ × ℂ → ℂ} {L M s : ℝ}

structure Strip (F : ℂ × ℂ → ℂ) (L : ℝ) : Prop where
  analytic : Differentiable ℂ F
  bounded : ∀ z w : ℂ, |z.im| ≤ 1/(10*L) → |w.im| ≤ 1/(10*L) → ‖F (z,w)‖ ≤ (cap L)^2

def RealBound (F : ℂ × ℂ → ℂ) (M : ℝ) : Prop :=
  ∀ x y : ℝ, ‖F (x,y)‖ ≤ M

private def line (z : ℂ) (s : ℝ) (u : ℂ) : ℂ :=
  z.re + Complex.I * u * (z.im / s : ℝ)

private lemma line_eq (z : ℂ) (hs : 0 < s) : line z s s = z := by
  apply Complex.ext <;> simp [line]
  field_simp

private lemma line_bound (z u : ℂ) (hs : 0 < s) (hz : |z.im| ≤ s) :
    |(line z s u).im| ≤ |u.re| := by
  simp only [line,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,zero_mul,one_mul,zero_add,mul_zero,abs_mul,abs_div,abs_of_pos hs]
  exact mul_le_of_le_one_right (abs_nonneg _) (by rwa [div_le_one hs])

private lemma real_bound (h : RealBound F M) (z w : ℂ) (hz : z.im = 0) (hw : w.im = 0) :
    ‖F (z,w)‖ ≤ M := by
  have ez : (z.re:ℂ) = z := by apply Complex.ext <;> simp [hz]
  have ew : (w.re:ℂ) = w := by apply Complex.ext <;> simp [hw]
  simpa only [ez,ew] using h z.re w.re

private lemma cap_exponential (hL : 10^27 ≤ L) : (cap L)^2 ≤ exp (4*log L) := by
  have hl : 0 < L := lt_of_lt_of_le (by norm_num) hL
  rw [cap_sq hl,← Real.log_le_log_iff (by positivity) (by positivity),Real.log_exp,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  have hf := Real.log_le_log (by positivity) hL
  rw [Real.log_pow] at hf
  norm_num at hf ⊢
  linarith only [hf,log_ten_lower]

lemma Strip.shift (h : Strip F L) (hL : 10^27 ≤ L) (hm : 1 ≤ M) (hb : RealBound F M)
    (hs : 0 < s) (hs' : s ≤ 1/(10*L)) (z w : ℂ) (hz : |z.im| ≤ s) (hw : |w.im| ≤ s) :
    ‖F (z,w)‖ ≤ M * exp (40*L*log L*s) := by
  have hl : 0 < L := lt_of_lt_of_le (by norm_num) hL
  let u := 1/(10*L)
  have hu : 0 < u := by unfold u; positivity
  let g (a : ℂ) := F (line z s a,line w s a)
  have hd : Differentiable ℂ g := h.analytic.comp (show Differentiable ℂ
      (fun a => (line z s a,line w s a)) by unfold line; fun_prop)
  have hg (a : ℂ) (ha : |a.re| ≤ u) : ‖g a‖ ≤ (cap L)^2 :=
    h.bounded _ _ ((line_bound _ _ hs hz).trans ha) ((line_bound _ _ hs hw).trans ha)
  have hi : BddAbove ((norm ∘ g) '' verticalClosedStrip 0 u) := by
    refine ⟨(cap L)^2,?_⟩
    rintro _ ⟨a,ha,rfl⟩
    exact hg a (by rw [abs_of_nonneg ha.1]; exact ha.2)
  have h₀ : ∀ a ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖g a‖ ≤ M := by
    intro a ha
    change a.re = 0 at ha
    apply real_bound hb
    · exact abs_nonpos_iff.mp ((line_bound _ a hs hz).trans_eq (by rw [ha,abs_zero]))
    · exact abs_nonpos_iff.mp ((line_bound _ a hs hw).trans_eq (by rw [ha,abs_zero]))
  have h₁ : ∀ a ∈ Complex.re ⁻¹' {u}, ‖g a‖ ≤ M * exp (4 * log L) := by
    intro a ha
    change a.re = u at ha
    exact (hg a (by rw [ha,abs_of_pos hu])).trans
      ((cap_exponential hL).trans (le_mul_of_one_le_left (by positivity) hm))
  have he := norm_le_interp_of_mem_verticalClosedStrip' hu
    (show (s:ℂ) ∈ verticalClosedStrip 0 u from ⟨hs.le,hs'⟩)
    (hd.diffContOnCl) hi h₀ h₁
  unfold g at he
  rw [line_eq _ hs,line_eq _ hs,Complex.ofReal_re,sub_zero,sub_zero,
    Real.mul_rpow (by positivity) (by positivity),← mul_assoc,← Real.rpow_add
      (zero_lt_one.trans_le hm),sub_add_cancel,Real.rpow_one,← Real.exp_mul] at he
  apply he.trans_eq
  unfold u
  congr 2
  field_simp
  ring

/-- The real test arcs have radius one sixth of the Schwarz disk. -/
def arc (L : ℝ) := 1/(384*L*log L)

lemma arc_size (hL : 10^27 ≤ L) :
    0 < arc L ∧ arc L ≤ π ∧ 6 * arc L ≤ 1/(10*L) ∧ thickness L ≤ 6*arc L := by
  have hl : 1 < L := lt_of_lt_of_le (by norm_num) hL
  have hl' := zero_lt_one.trans hl
  have hg : 1 ≤ log L := by
    have he := Real.log_le_log (by positivity) hL
    rw [Real.log_pow] at he
    norm_num at he
    linarith only [he,log_ten_lower]
  have hh := Real.log_pos hl
  unfold arc thickness
  refine ⟨by positivity,?_,?_,?_⟩
  · apply le_trans _ pi_gt_three.le
    field_simp
    linarith only [one_le_mul_of_one_le_of_one_le hl.le hg]
  · field_simp
    linarith only [hg]
  · field_simp
    norm_num

lemma Strip.oscillation (h : Strip F L) (hL : 10^27 ≤ L) (hm : 1 ≤ M)
    (hb : RealBound F M) (x y : ℝ) {u v : ℝ} (hu : |u| ≤ arc L) (hv : |v| ≤ arc L) :
    ‖F ((x+u:ℝ),(y+v:ℝ)) - F (x,y)‖ ≤ M/2 := by
  let g (z : ℂ) := F (x+z*u,y+z*v)
  have hd : Differentiable ℂ g :=
    h.analytic.comp (show Differentiable ℂ (fun z => ((x:ℂ)+z*u,(y:ℂ)+z*v)) by fun_prop)
  obtain ⟨ha,_,hr,_⟩ := arc_size hL
  have hl : 1 < L := lt_of_lt_of_le (by norm_num) hL
  have hl' := zero_lt_one.trans hl
  have hg := Real.log_pos hl
  have hprice : exp (40*L*log L*(6*arc L)) ≤ 2 := by
    rw [← Real.le_log_iff_exp_le (by norm_num)]
    rw [show 40*L*log L*(6*arc L) = 5/8 by unfold arc; field_simp; norm_num]
    linarith only [Real.log_two_gt_d9]
  have h₀ : g 0 = F (x,y) := by simp [g]
  have maps : MapsTo g (ball 0 6) (closedBall (g 0) (3*M)) := by
    intro z hz
    have h₁ : |z.im| ≤ 6 := (Complex.abs_im_le_norm z).trans (by simpa using (mem_ball.mp hz).le)
    have hy (a b : ℝ) (hab : |b| ≤ arc L) : |((a:ℂ)+z*b).im| ≤ 6*arc L := by
      simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
        mul_zero,zero_add,abs_mul]
      exact mul_le_mul h₁ hab (abs_nonneg _) (by norm_num)
    have he := (h.shift hL hm hb (by positivity) hr _ _ (hy x u hu) (hy y v hv)).trans
      (mul_le_mul_of_nonneg_left hprice (zero_le_one.trans hm))
    rw [mem_closedBall,h₀,dist_eq_norm_sub]
    apply (norm_sub_le _ _).trans
    unfold g
    linarith only [he,hb x y]
  have he := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd.differentiableOn maps
    (show (1:ℂ) ∈ ball 0 6 by simp)
  rw [dist_zero_right,norm_one,mul_one,h₀,dist_eq_norm_sub] at he
  simpa [g,show 3*M/6 = M/2 by ring] using he

lemma Strip.small_shift (h : Strip F L) (hL : 10^27 ≤ L) (hm : 1 ≤ M)
    (hb : RealBound F M) (z w : ℂ) (hz : |z.im| ≤ thickness L) (hw : |w.im| ≤ thickness L) :
    ‖F (z,w)‖ ≤ 1.5*M := by
  obtain ⟨_,_,hr,hs⟩ := arc_size hL
  have hl : 1 < L := lt_of_lt_of_le (by norm_num) hL
  have hl' := zero_lt_one.trans hl
  have hg := Real.log_pos hl
  have hp : 0 < thickness L := by unfold thickness; positivity
  have he : exp (40*L*log L*thickness L) ≤ 1.5 := by
    have hh : 40*L*log L*thickness L = 0.004 := by unfold thickness; field_simp; norm_num
    rw [hh]
    have hi := Real.norm_exp_sub_one_sub_id_le (x:=0.004) (by norm_num)
    norm_num [Real.norm_eq_abs] at hi
    linarith only [(abs_le.mp hi).2]
  rw [mul_comm]
  exact (h.shift hL hm hb hp (hs.trans hr) z w hz hw).trans
    (mul_le_mul_of_nonneg_left he (zero_le_one.trans hm))

end Kpz.Profile.UniformColour.Certificate.Square.Angular
