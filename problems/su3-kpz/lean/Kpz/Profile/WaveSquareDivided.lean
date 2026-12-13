module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Pointwise convergence from a real interval

A divided difference at a real centre preserves convergence on
the rest of the interval. On a sufficiently large circle its normalized
supremum decreases by a factor of two. Iterating this observation gives
convergence at the chosen complex point.
-/

@[expose] public section

noncomputable section

open Set Filter Metric
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Square.Divided

def radius (z : ℂ) := 5 + 4 * ‖z‖

def reduce (z : ℂ) (c : ℝ) (f : ℂ → ℂ) (w : ℂ) :=
  (z - c) * dslope f (c:ℂ) w

variable {f : ℂ → ℂ} {z : ℂ} {c M : ℝ}

lemma entire (z : ℂ) (c : ℝ) (hf : Differentiable ℂ f) :
    Differentiable ℂ (reduce z c f) := by
  have hd : Differentiable ℂ (dslope f (c:ℂ)) := by
    rw [← differentiableOn_univ,Complex.differentiableOn_dslope univ_mem]
    exact hf.differentiableOn
  exact hd.const_mul _

lemma decreases (hf : Differentiable ℂ f) (hd : 0 ≤ M) (hc : |c| ≤ 1)
    (hb : ∀ w, ‖w‖ ≤ radius z → ‖f w‖ ≤ M) :
    ∀ w, ‖w‖ ≤ radius z → ‖reduce z c f w‖ ≤ M/2 := by
  have hr : (radius z) ≠ 0 := by unfold radius; positivity
  intro x hx
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball (x := (0:ℂ)) (r := radius z)) (entire z c hf).diffContOnCl
  · rw [frontier_ball _ hr]
    intro w hw
    rw [mem_sphere,dist_zero_right] at hw
    have hc' : ‖(c:ℂ)‖ ≤ 1 := by simpa using hc
    have h₁ : 1 ≤ radius z := by unfold radius; linarith only [norm_nonneg z]
    have h₂ : 4*(1+‖z‖) ≤ ‖w-c‖ := by
      unfold radius at hw
      linarith only [norm_le_norm_sub_add w (c:ℂ),hw,hc']
    apply (mul_le_mul_iff_right₀ (show 0 < ‖w-c‖ from lt_of_lt_of_le (by positivity) h₂)).mp
    rw [reduce,norm_mul,mul_left_comm,← norm_smul,sub_smul_dslope]
    have hdw := (norm_sub_le (f w) (f c)).trans
      (add_le_add (hb w hw.le) (hb c (hc'.trans h₁)))
    have he := mul_le_mul ((norm_sub_le z (c:ℂ)).trans (add_le_add_right hc' _))
      hdw (norm_nonneg _) (by positivity)
    exact he.trans (by linarith only [mul_le_mul_of_nonneg_right h₂ hd])
  · rwa [closure_ball _ hr,mem_closedBall,dist_zero_right]

lemma real (z : ℂ) (F : ℕ → ℂ → ℂ) {c x : ℝ} (hx : c < x)
    (ht : Tendsto (fun n => F n x) atTop (𝓝 0))
    (hc : Tendsto (fun n => F n c) atTop (𝓝 0)) :
    Tendsto (fun n => reduce z c (F n) x) atTop (𝓝 0) := by
  have h : (x:ℂ) ≠ c := by exact_mod_cast hx.ne'
  simpa only [reduce,dslope_of_ne _ h,slope_def_module,smul_eq_mul,
    sub_zero,mul_zero] using ((ht.sub hc).const_mul ((x:ℂ)-c)⁻¹).const_mul (z-c)

private lemma recurse (z : ℂ) (k : ℕ) {M a : ℝ} {F : ℕ → ℂ → ℂ}
    (hM : 0 ≤ M) (ha : 0 ≤ a) (ha' : a < 0.5)
    (hf : ∀ᶠ n in atTop, Differentiable ℂ (F n))
    (hb : ∀ᶠ n in atTop, ∀ w, ‖w‖ ≤ radius z → ‖F n w‖ ≤ M)
    (ht : ∀ x ∈ Ioo a 0.5, Tendsto (fun n => F n x) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ‖F n z‖ ≤ (1/2:ℝ)^k*M + ε := by
  induction k generalizing a M F ε with
  | zero =>
    filter_upwards [hb] with n hn
    rw [pow_zero,one_mul]
    exact (hn z (by unfold radius; linarith only [norm_nonneg z])).trans
      (le_add_of_nonneg_right hε.le)
  | succ k ih =>
    obtain ⟨c,hac,hc⟩ := exists_between ha'
    have hp := ha.trans hac.le
    have hm := ht c ⟨hac,hc⟩
    let G := fun n => reduce z c (F n)
    have hg : ∀ᶠ n in atTop, Differentiable ℂ (G n) :=
      hf.mono fun n hn => entire z c hn
    have hb' : ∀ᶠ n in atTop, ∀ w, ‖w‖ ≤ radius z → ‖G n w‖ ≤ M/2 := by
      filter_upwards [hf,hb] with n hn hn'
      exact decreases hn hM (by rw [abs_of_nonneg hp]; linarith only [hc]) hn'
    have hh := ih (show 0 ≤ M/2 by positivity) hp hc hg hb'
      (fun x hx => real z F hx.1 (ht x ⟨hac.trans hx.1,hx.2⟩) hm) (half_pos hε)
    have hsmall := (Metric.tendsto_nhds.mp hm) (ε/2) (half_pos hε)
    filter_upwards [hh,hsmall] with n hn hn'
    rw [dist_zero_right] at hn'
    have he : G n z = F n z - F n c := sub_smul_dslope (F n) c z
    rw [he] at hn
    rw [pow_succ]
    linarith only [hn,hn',norm_le_norm_sub_add (F n z) (F n c)]

theorem point (z : ℂ) {F : ℕ → ℂ → ℂ}
    (hf : ∀ᶠ n in atTop, Differentiable ℂ (F n))
    (hb : ∃ M, 0 ≤ M ∧ ∀ᶠ n in atTop, ∀ w, ‖w‖ ≤ radius z → ‖F n w‖ ≤ M)
    (ht : ∀ x ∈ Ioo (0:ℝ) 0.5, Tendsto (fun n => F n x) atTop (𝓝 0)) :
    Tendsto (fun n => F n z) atTop (𝓝 0) := by
  obtain ⟨M,hM,hb⟩ := hb
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const M
  rw [zero_mul] at hl
  obtain ⟨k,hk⟩ := (hl.eventually (gt_mem_nhds (half_pos hε))).exists
  filter_upwards [recurse z k hM le_rfl (by norm_num) hf hb ht (half_pos hε)] with n hn
  rw [dist_zero_right]
  linarith only [hk,hn]

end Kpz.Profile.UniformColour.Certificate.Square.Divided
