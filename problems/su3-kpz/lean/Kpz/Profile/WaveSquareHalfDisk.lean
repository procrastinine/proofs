module

public import Kpz.Profile.WaveSquarePrices
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Harmonic measure in a half disk

The map z ↦ (1+z)/(1−z) sends the upper half disk into the first
quadrant. Its argument gives the harmonic weight of the circular arc.
Multiplication by 1−z² removes the two corner singularities. This costs
a factor two on the arc and loses nothing on the imaginary radius.
-/

@[expose] public section

noncomputable section

open Real Set Filter Metric
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Square

private lemma arctan_upper {x : ℝ} (hx : 0 ≤ x) :
    arctan x ≤ x - x^3/3 + x^5/5 := by
  let f := fun y : ℝ => y - y^3/3 + y^5/5 - arctan y
  have h (y : ℝ) : HasDerivAt f (1-y^2+y^4-1/(1+y^2)) y := by
    have hy := hasDerivAt_id' y
    convert (((hy.sub ((hy.pow 3).div_const 3)).add
      ((hy.pow 5).div_const 5)).sub (Real.hasDerivAt_arctan y)) using 1
    ring
  have hm : Monotone f := by
    apply monotone_of_deriv_nonneg (fun y => (h y).differentiableAt)
    intro y
    rw [(h y).deriv]
    have hp : 0 < 1 + y^2 := by positivity
    field_simp
    nlinarith only [sq_nonneg (y^3)]
  have he := hm hx
  simp only [f, zero_pow (by decide : (3:ℕ) ≠ 0),zero_pow (by decide : (5:ℕ) ≠ 0),
    Real.arctan_zero] at he
  linarith only [he]

lemma Window.depth_bounds (w : Window) : 0 < w.depth ∧ w.depth < 1 := by
  cases w <;> norm_num [Window.depth]

lemma Window.weight (w : Window) : 4 * arctan w.depth / π ≤ w.exponent := by
  rw [div_le_iff₀ Real.pi_pos]
  have h := arctan_upper w.depth_bounds.1.le
  cases w <;> norm_num [Window.depth, Window.exponent] at h ⊢ <;>
    linarith only [h,Real.pi_gt_d4]

namespace HalfDisk

private def region : Set ℂ := ball 0 1 ∩ {z : ℂ | 0 < z.im}

private lemma closed {z : ℂ} (h : z ∈ closure region) :
    ‖z‖ ≤ 1 ∧ 0 ≤ z.im := by
  have hs : region ⊆ closedBall 0 1 ∩ {w : ℂ | 0 ≤ w.im} :=
    fun z hz => ⟨ball_subset_closedBall hz.1,(show 0 < z.im from hz.2).le⟩
  have he := closure_minimal hs (isClosed_closedBall.inter
    (isClosed_le continuous_const Complex.continuous_im)) h
  exact ⟨by simpa only [mem_closedBall,dist_zero_right] using he.1,he.2⟩

private lemma boundary {z : ℂ} (h : z ∈ frontier region) :
    z.im = 0 ∨ ‖z‖ = 1 := by
  obtain ⟨hz,hi⟩ := closed (frontier_subset_closure h)
  by_cases hx : z.im = 0
  · exact Or.inl hx
  right
  apply hz.eq_or_lt.resolve_right
  intro hlt
  have hu : z ∈ region := ⟨by simpa only [mem_ball,dist_zero_right] using hlt,
    lt_of_le_of_ne hi (Ne.symm hx)⟩
  have hopen : IsOpen region :=
    isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  exact h.2 (hopen.interior_eq.symm ▸ hu)

private def cayley (z : ℂ) : ℂ := (1+z)/(1-z)

private lemma parts (z : ℂ) :
    (cayley z).re = (1-‖z‖^2)/Complex.normSq (1-z) ∧
    (cayley z).im = (2*z.im)/Complex.normSq (1-z) := by
  rw [Complex.sq_norm z]
  simp only [cayley,Complex.div_re,Complex.div_im,Complex.one_re,Complex.one_im,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.normSq_apply]
  constructor <;> ring

private lemma regular {z : ℂ} (hz : ‖z‖ < 1 ∨ 0 < z.im) :
    1-z ≠ 0 ∧ cayley z ∈ Complex.slitPlane := by
  have he : 1-z ≠ 0 := by
    intro hh
    rw [← sub_eq_zero.mp hh] at hz
    simp at hz
  have hp := Complex.normSq_pos.mpr he
  refine ⟨he,?_⟩
  rw [Complex.mem_slitPlane_iff, (parts z).1, (parts z).2]
  rcases hz with hlo|hi
  · exact Or.inl (div_pos (by nlinarith only [hlo, norm_nonneg z]) hp)
  exact Or.inr (div_pos (by positivity) hp).ne'

private lemma arg_nonneg {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ (cayley z).arg := by
  rw [Complex.arg_nonneg_iff, (parts z).2]
  exact div_nonneg (by positivity) (Complex.normSq_nonneg _)

private lemma arc {z : ℂ} (hz : ‖z‖ = 1) (hi : 0 < z.im) :
    (cayley z).arg = π/2 := by
  have hp := Complex.normSq_pos.mpr (regular (Or.inr hi)).1
  rw [Complex.arg_eq_pi_div_two_iff, (parts z).1, (parts z).2, hz]
  exact ⟨by simp,by positivity⟩

private lemma axis {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    (cayley (r * Complex.I)).arg = 2 * arctan r := by
  let z := (r:ℂ) * Complex.I
  have hz : ‖z‖ = r := by simp [z,abs_of_pos hr]
  have hi : z.im = r := by simp [z]
  have hp := Complex.normSq_pos.mpr (regular (z := z) (Or.inl (hz.trans_lt hr'))).1
  have hr₁ : 0 < (cayley z).re := by
    rw [(parts z).1,hz]
    exact div_pos (by nlinarith) hp
  have hl : -(π/2) < (cayley z).arg :=
    (neg_lt_zero.mpr (by positivity : 0 < π/2)).trans_le (arg_nonneg (hi.trans_gt hr).le)
  have hu := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hr₁)
  change (cayley z).arg = _
  rw [← Real.arctan_tan hl hu, Complex.tan_arg, (parts z).1, (parts z).2, hi, hz,
    Real.two_mul_arctan (by linarith only [hr]) hr', div_div_div_cancel_right₀ hp.ne']

private def barrier (t : ℝ) (z : ℂ) :=
  (1-z^2) * Complex.exp (((2*t/π:ℝ):ℂ)*Complex.I*Complex.log (cayley z))

private lemma norm_barrier (t : ℝ) (z : ℂ) :
    ‖barrier t z‖ = ‖1-z^2‖ * exp (-(2*t/π)*(cayley z).arg) := by
  rw [barrier,norm_mul,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im,Complex.log_im]

private lemma norm_diameter {z : ℂ} (hz : ‖z‖ ≤ 1) (hi : z.im = 0) :
    ‖1-z^2‖ ≤ 1 := by
  have hr := Complex.re_add_im z
  simp only [hi,Complex.ofReal_zero,zero_mul,add_zero] at hr
  have hb : z.re^2 ≤ 1 := by
    have he := (Complex.abs_re_le_norm z).trans hz
    nlinarith only [(abs_le.mp he).1,(abs_le.mp he).2]
  rw [← hr, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hb)]
  exact sub_le_self _ (sq_nonneg _)

private lemma small {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hi : 0 ≤ z.im) :
    ‖barrier t z‖ ≤ ‖1-z^2‖ := by
  rw [norm_barrier]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity))
      (arg_nonneg hi)))

private lemma smooth (t : ℝ) {z : ℂ} (hz : ‖z‖ < 1 ∨ 0 < z.im) :
    DifferentiableAt ℂ (barrier t) z := by
  obtain ⟨he,hp⟩ := regular hz
  have hc : DifferentiableAt ℂ cayley z := by unfold cayley; fun_prop (disch := assumption)
  exact (show DifferentiableAt ℂ (fun z : ℂ => 1-z^2) z by fun_prop).mul
    ((hc.clog hp).const_mul _).cexp

private lemma continuous {t : ℝ} (ht : 0 ≤ t) : DiffContOnCl ℂ (barrier t) region := by
  refine ⟨fun z hz => (smooth t (z := z) (Or.inr hz.2)).differentiableWithinAt,?_⟩
  intro z hz
  obtain ⟨hn,hi⟩ := closed hz
  by_cases he : ‖z‖ < 1 ∨ 0 < z.im
  · exact (smooth t he).continuousAt.continuousWithinAt
  push Not at he
  have h₀ : 1-z^2 = 0 := by
    have hm := Complex.sq_norm z
    rw [hn.antisymm he.1, Complex.normSq_apply, hi.antisymm' he.2] at hm
    apply Complex.ext <;> simp [pow_two,hi.antisymm' he.2]
    nlinarith only [hm]
  have htend : Tendsto (fun w : ℂ => ‖1-w^2‖) (𝓝[closure region] z) (𝓝 0) := by
    have hc : Continuous (fun w : ℂ => ‖1-w^2‖) := by fun_prop
    simpa only [h₀,norm_zero] using hc.continuousWithinAt (s := closure region) (x := z)
      |>.tendsto
  rw [ContinuousWithinAt,show barrier t z = 0 by rw [barrier,h₀,zero_mul],
    tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_mem_nhdsWithin.mono fun _ hw => small ht (closed hw).2) htend

private lemma boundary_value {m M t : ℝ} {z : ℂ} {f : ℂ → ℂ}
    (hm : 0 < m) (hM : 0 < M) (ht : 0 ≤ t) (he : t = log (2*M) - log m)
    (h : ∀ z, ‖z‖ ≤ 1 → ‖f z‖ ≤ M)
    (h' : ∀ z, ‖z‖ ≤ 1 → z.im = 0 → ‖f z‖ ≤ m)
    (hz : z ∈ frontier region) : ‖f z * barrier t z‖ ≤ m := by
  obtain ⟨hn,hi⟩ := closed (frontier_subset_closure hz)
  rw [norm_mul]
  rcases hi.eq_or_lt with hi|hi
  · exact (mul_le_of_le_one_right (norm_nonneg _) ((small ht hi.le).trans
      (norm_diameter hn hi.symm))).trans (h' z hn hi.symm)
  have hu := (boundary hz).resolve_left hi.ne'
  rw [norm_barrier,arc hu hi,show -(2*t/π)*(π/2) = -t by field_simp]
  have hb : ‖1-z^2‖ ≤ 2 := (norm_sub_le _ _).trans (by simp [norm_pow,hu]; norm_num)
  apply (mul_le_mul (h z hn) (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le)
    (by positivity) hM.le).trans_eq
  rw [he,neg_sub,Real.exp_sub,Real.exp_log hm,Real.exp_log (by positivity)]
  field_simp

private lemma on_axis (r : ℝ) : 1 ≤ ‖1-((r:ℂ)*Complex.I)^2‖ := by
  rw [mul_pow,Complex.I_sq,mul_neg_one,sub_neg_eq_add,← Complex.ofReal_pow,
    ← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real, Real.norm_eq_abs]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_abs_self _)

/-- Interpolation between a small bound on the diameter and a uniform bound
on the disk. The height enters through the harmonic weight of the arc. -/
theorem estimate {m M r η : ℝ} {f : ℂ → ℂ} (hm : 0 < m) (hM : 0 < M)
    (horder : log m ≤ log (2*M))
    (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (h : ∀ z, ‖z‖ ≤ 1 → ‖f z‖ ≤ M)
    (h' : ∀ z, ‖z‖ ≤ 1 → z.im = 0 → ‖f z‖ ≤ m)
    (hr : 0 < r) (hr' : r < 1) (hη : 4*arctan r / π ≤ η) :
    ‖f ((r:ℂ)*Complex.I)‖ ≤ exp ((1-η)*log m + η*log (2*M)) := by
  let t := log (2*M) - log m
  have ht : 0 ≤ t := sub_nonneg.mpr horder
  have hd : DiffContOnCl ℂ f region := by
    apply DifferentiableOn.diffContOnCl
    exact hf.mono (fun _ hz => by simpa only [mem_closedBall,dist_zero_right] using (closed hz).1)
  have hg : DiffContOnCl ℂ (fun z => f z * barrier t z) region :=
    ⟨hd.differentiableOn.mul (continuous ht).differentiableOn,
      hd.continuousOn.mul (continuous ht).continuousOn⟩
  have hz : (r:ℂ)*Complex.I ∈ closure region := by
    apply subset_closure
    refine ⟨?_,?_⟩
    · simpa [mem_ball,abs_of_pos hr] using hr'
    · change 0 < ((r:ℂ)*Complex.I).im
      simpa using hr
  have he := Complex.norm_le_of_forall_mem_frontier_norm_le
    (Metric.isBounded_ball.subset (inter_subset_left (s := ball (0:ℂ) 1))) hg
    (fun z h₀ => boundary_value hm hM ht rfl h h' h₀) hz
  rw [norm_mul,norm_barrier,axis hr hr',← mul_assoc] at he
  have hh := (le_div_iff₀ (Real.exp_pos _)).mpr he
  refine (le_mul_of_one_le_right (norm_nonneg _) (on_axis r)).trans (hh.trans ?_)
  conv_lhs => lhs; rw [← Real.exp_log hm]
  rw [← Real.exp_sub,Real.exp_le_exp]
  have hk := mul_le_mul_of_nonneg_right hη ht
  unfold t at hk ⊢
  simp only [div_eq_mul_inv] at hk ⊢
  linarith only [hk]

end HalfDisk

end Kpz.Profile.UniformColour.Certificate.Square
