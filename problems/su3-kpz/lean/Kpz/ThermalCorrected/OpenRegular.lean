module

public import Kpz.YangianEnergy.AnalyticRatio

/-!
# A uniform zero-free disk for open partition functions

The logarithm of an open partition function has an order-one boundary
term. We therefore take a difference of adjacent partition ratios. If the
result is exponentially small on a real interval, then the corresponding
determinant is exponentially small on a complex disk. A lower bound for
two consecutive volumes propagates throughout that disk.
-/
@[expose] public section
noncomputable section

open Filter Set Topology Metric

namespace Kpz.Yangian.Thermodynamic

variable {P : ℕ → ℂ → ℂ}

private def barrier (b c : ℝ) (n : ℕ) := b + c^n / (b*(1-c))

private theorem lower_step {b q : ℝ} (hb : 0 < b) (hq : 0 < q) (hr : q < b^2)
    {n : ℕ} {x y z : ℂ}
    (hx : b^n ≤ ‖x‖) (hy : barrier b (q/b^2) n * ‖x‖ ≤ ‖y‖)
    (he : ‖z*x - y*y‖ ≤ q^n) :
    b^(n+1) ≤ ‖y‖ ∧ barrier b (q/b^2) (n+1) * ‖y‖ ≤ ‖z‖ := by
  let c := q/b^2
  have hc : 0 < c := by unfold c; positivity
  have hc' : 0 < 1-c := sub_pos.mpr ((div_lt_one (by positivity : 0 < b^2)).mpr hr)
  have h₁ : b^(n+1) ≤ ‖y‖ := by
    rw [pow_succ']
    exact (mul_le_mul (show b ≤ barrier b c n from le_add_of_nonneg_right (by positivity))
      hx (by positivity) (by unfold barrier; positivity)).trans hy
  have h₂ : q^n ≤ (barrier b c n - barrier b c (n+1)) * ‖x‖ * ‖y‖ := by
    have eq : barrier b c n - barrier b c (n+1) = c^n / b := by
      unfold barrier
      rw [pow_succ]
      field_simp
      ring
    rw [eq]
    refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left hx (by positivity))
      h₁ (by positivity) (by positivity))
    unfold c
    rw [div_pow, pow_succ b n]
    have hpow : (b^2)^n = (b^n)^2 := by rw [← pow_mul, ← pow_mul']
    rw [hpow]
    field_simp
    exact le_rfl
  have h₃ := norm_le_norm_add_norm_sub (z*x) (y*y)
  rw [norm_mul, norm_mul] at h₃
  have h₄ := mul_le_mul_of_nonneg_right hy (norm_nonneg y)
  refine ⟨h₁, (mul_le_mul_iff_left₀ ((pow_pos hb n).trans_le hx)).mp ?_⟩
  change barrier b c (n+1) * ‖y‖ * ‖x‖ ≤ _
  change barrier b c n * ‖x‖ * ‖y‖ ≤ _ at h₄
  linarith only [h₂,h₃,h₄,he]

theorem Normalized.regular_of_determinant (hp : Normalized P)
    (he : Small (difference (fun n => P (n+1)) P)) : Regular P := by
  obtain ⟨R,q,hR,hq,hr,hd⟩ := he
  intro a ha ha'
  obtain ⟨b,hb,hb',hmax⟩ := cube_above (ha.trans_le (le_max_left a q)) (max_lt ha' hr)
  have h₃ : b^3 ≤ b^2 := pow_le_pow_of_le_one hb.le hb'.le (by decide)
  have hab := (lt_of_le_of_lt (le_max_left _ _) hmax).trans_le
    (show b^3 ≤ b by simpa using pow_le_pow_of_le_one hb.le hb'.le (show 1 ≤ 3 by decide))
  have hq' := (lt_of_le_of_lt (le_max_right _ _) hmax).trans_le h₃
  let c := q/b^2
  have hc : 0 < c := by unfold c; positivity
  have hc' : c < 1 := (div_lt_one (by positivity : 0 < b^2)).mpr hq'
  have hbar : Tendsto (barrier b c) atTop (𝓝 b) := by
    change Tendsto (fun n : ℕ => b + c^n / (b*(1-c))) atTop (𝓝 b)
    simpa only [zero_div, add_zero] using
      (tendsto_const_nhds (x:=b) (f:=atTop)).add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc').div_const (b*(1-c)))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hd
  obtain ⟨n,⟨⟨⟨⟨⟨hn,hn'⟩,hu⟩,hv⟩,hf⟩,hg⟩,ht⟩ :=
    ((((((eventually_ge_atTop N).and (eventually_ge_atTop (1:ℕ))).and hp.origin).and
      ((tendsto_add_atTop_nat 1).eventually hp.origin)).and hp.entire.holomorphic).and
      ((tendsto_add_atTop_nat 1).eventually hp.entire.holomorphic)).and
      (hbar.eventually (gt_mem_nhds hb')) |>.exists
  have hw : ∀ᶠ z in 𝓝 (0:ℂ), b^n < ‖P n z‖ :=
    continuousAt_const.eventually_lt (hf.continuous.continuousAt.norm)
      (by rw [hu, norm_one]; exact pow_lt_one₀ hb.le hb' (by omega))
  have hu' : ∀ᶠ z in 𝓝 (0:ℂ), barrier b c n * ‖P n z‖ < ‖P (n+1) z‖ :=
    (continuousAt_const.mul hf.continuous.continuousAt.norm).eventually_lt
      (hg.continuous.continuousAt.norm) (by simp only [Pi.mul_apply,hu,hv,norm_one,mul_one]; exact ht)
  obtain ⟨r,hᵣ,h₀⟩ := Metric.mem_nhds_iff.mp (hw.and hu')
  refine ⟨min r R, lt_min hᵣ hR, ?_⟩
  filter_upwards [eventually_ge_atTop n] with m hm z hz
  obtain ⟨hzr,hzR⟩ := lt_min_iff.mp hz
  refine (pow_le_pow_left₀ ha.le hab.le m).trans ?_
  suffices v : b^m ≤ ‖P m z‖ ∧ barrier b c m * ‖P m z‖ ≤ ‖P (m+1) z‖ from v.1
  induction m, hm using Nat.le_induction with
  | base =>
    obtain ⟨u,v⟩ := h₀ (mem_ball_zero_iff.mpr hzr)
    exact ⟨u.le,v.le⟩
  | succ k hk ih =>
    exact lower_step hb hq hq' ih.1 ih.2 (hN k (hn.trans hk) z hzR)

theorem Normalized.regular_of_step (hp : Normalized P)
    {f : ℕ → ℝ → ℝ} {R q C : ℝ} (hR : 0 < R) (hc : 0 ≤ C) (hq : 0 < q) (hr : q < 1)
    (he : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, |x| ≤ R → P (n+1) x = (f n x:ℂ)*P n x)
    (hg : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, |x| ≤ R → |f (n+1) x - f n x| ≤ C * q^n) :
    Regular P :=
  hp.regular_of_determinant (hp.difference_small (hp.entire.next le_rfl)
    hR hc hq hr he hg)

end Kpz.Yangian.Thermodynamic

