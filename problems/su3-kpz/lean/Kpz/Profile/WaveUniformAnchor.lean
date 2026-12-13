module

public import Kpz.Profile.WaveUniformCellPhase

/-!
# Control of a fixed reference phase
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile.UniformColour.Certificate

open Clock Angular

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} {n H x : ℝ}

private lemma short_chain_cost (hp : 0 < H) (hh : H ≤ 1/10^9) :
    4.1*(7-log H)*H^(2/5:ℝ) ≤ 1 := by
  have hq : H^(3/10:ℝ) ≤ 1/100 := by
    have ht : H^(1/10:ℝ) ≤ 1/5 := by
      apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) (by norm_num)
      rw [← Real.rpow_mul_natCast hp.le]
      norm_num
      linarith
    rw [show (3/10:ℝ)=(1/10)*(3:ℕ) by norm_num,Real.rpow_mul_natCast hp.le]
    exact (pow_le_pow_left₀ (by positivity) ht 3).trans (by norm_num)
  have hx := Real.log_le_sub_one_of_pos (by positivity : 0 < H^(-(1/10:ℝ)))
  rw [Real.log_rpow hp] at hx
  have hu : 7-log H ≤ 10 * H^(-(1/10:ℝ)) := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ H^(2/5:ℝ))
  rw [mul_assoc,← Real.rpow_add hp,show -(1/10:ℝ)+2/5=3/10 by norm_num] at h₁
  linarith only [h₁,hq]

lemma Angular.Law.to_middle (hl : Law D n) (hm : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D)
    (hc : UnitCost D) (hn : Large n) (hx : x ∈ Icc (0:ℝ) 5) (b : ℝ)
    (hv : middleStep n ≤ H) (hh : H ≤ 1/10^9) :
    |lpNorm (1-centre D b H x) 2 D.ν - lpNorm (1-centre D b (middleStep n) x) 2 D.ν| ≤ 1 := by
  have hp : 0 < middleStep n := by have := hn.positive; unfold middleStep; positivity
  have hq := hp.trans_le hv
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le
    (by linarith only [hh])).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ) < 2))
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds hp)).exists
  refine (lp_variation (unit hm hs hc hx b hq (by linarith only [hh])).finite
    (unit hm hs hc hx b hp (by linarith only [hv,hh])).finite).trans ?_
  exact (hl.chain hm hs hc hn hx b k hv hh (le_of_lt hk)).trans (short_chain_cost hq hh)

theorem Segment.eventually_control (hm : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D)
    (hc : UnitCost D) (hp : 0 < n) (hn : 320000 ≤ log n) :
    CellControl D n := by
  intro b
  have hl := Real.log_le_log hp (by linarith : n ≤ 2*n)
  linarith only [Angular.fixed_phase hm hs hc b,hn,hl]


lemma Angular.position_cost (hm : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D)
    (hc : UnitCost D) (hx : x ∈ Icc (0:ℝ) 5) (b : ℝ) (hh : 0 < H) (hu : H ≤ 1/10^9) :
    lpNorm (1-centre D b H 0) 2 D.ν ≤ lpNorm (1-centre D b H x) 2 D.ν + 4 := by
  rcases hx.1.eq_or_lt with h|h
  · rw [← h]; linarith
  let f := fun a y => phase (x/2 * D.p a y)
  have hf (a : ℝ) : Measurable (f a) := by unfold f phase; fun_prop
  have hi (a : ℝ) : (∫ y, ‖(1-f a) y‖ ^ 2 ∂D.ν) = x/2 :=
    single hm hs hc a (by positivity)
  have hv (a : ℝ) : MemLp (1-f a) 2 D.ν :=
    (memLp_two_iff_integrable_sq_norm (measurable_const.sub (hf a)).aestronglyMeasurable).mpr
      (Integrable.of_integral_ne_zero ((hi a).trans_ne (by positivity)))
  have hw (a : ℝ) : lpNorm (1-f a) 2 D.ν ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [second_norm (hv a),hi]
    linarith only [hx.2]
  let a := b+H/2
  let c := b-H/2
  have he : centre D b H 0 / centre D b H x = f a * f c := by
    funext y
    simp only [centre,Pi.div_apply,Pi.mul_apply,f,a,c,phase,← Complex.exp_sub,← Complex.exp_add]
    congr 1
    push_cast
    ring
  have ht := unit hm hs hc hx b hh (by linarith)
  have hz := unit hm hs hc (by norm_num : (0:ℝ) ∈ Icc (0:ℝ) 5) b hh (by linarith)
  have he' : f a * f c / f c = f a := by
    funext y
    exact mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)
  have hr := ratio D.ν ((hf a).mul (hf c)) (hf c) (fun _ => Complex.norm_exp_I_mul_ofReal _)
  rw [he'] at hr
  refine sub_le_iff_le_add'.mp ((le_abs_self _).trans
    ((lp_variation hz.finite ht.finite).trans ?_))
  rw [← ratio _ hz.measurable ht.measurable ht.unit,he,
    show 1-f a*f c = (1-f c)-(f a*f c-f c) by abel]
  refine (lpNorm_sub_le (hv c) (by norm_num)).trans ?_
  rw [← hr]
  linarith only [hw a,hw c]

end Kpz.Profile.UniformColour.Certificate
