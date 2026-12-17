module

public import Kpz.YangianEnergy.AnalyticPressure
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Analyticity of thermodynamic ratios

A normalized partition function with an extensive logarithmic
derivative and exponentially small corrections admits an analytic
limit theorem for insertions. It suffices that the normalized
expectations converge geometrically on a real interval. We pass
to the complex plane before taking any derivatives.
-/
@[expose] public section
noncomputable section

open Filter Set Topology Metric

namespace Kpz.Yangian.Thermodynamic



variable {P N : ℕ → ℂ → ℂ}

def difference (N P : ℕ → ℂ → ℂ) (n : ℕ) (z : ℂ) :=
  N (n+1) z * P n z - N n z * P (n+1) z

theorem Normalized.difference_small (hp : Normalized P) (hn : Growth N)
    {f : ℕ → ℝ → ℝ} {R q C : ℝ} (hR : 0 < R) (hc : 0 ≤ C) (hq : 0 < q) (hr : q < 1)
    (he : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, |x| ≤ R → N n x = (f n x:ℂ)*P n x)
    (hg : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, |x| ≤ R → |f (n+1) x - f n x| ≤ C * q^n) :
    Small (difference N P) := by
  have hd : Growth (difference N P) :=
    ((hn.next le_rfl).mul hp.entire).sub (hn.mul (hp.entire.next le_rfl))
  refine hd.small_of_cost (C := C) hq hr ?_
  intro a ha
  obtain ⟨s,hs,ht⟩ := hp.slow a ha
  refine ⟨min R s,lt_min hR hs,?_⟩
  filter_upwards [he, (tendsto_add_atTop_nat 1).eventually he, hg, ht,
    (tendsto_add_atTop_nat 1).eventually ht,eventually_ge_atTop 1] with n h₁ h₂ h₃ h₄ h₅ h₆
  intro x hx
  obtain ⟨hu,hv⟩ := le_min_iff.mp hx
  have hd : difference N P n x = ((f (n+1) x - f n x:ℝ):ℂ) * (P n x * P (n+1) x) := by
    rw [difference, h₁ x hu, h₂ x hu, Complex.ofReal_sub]
    ring
  rw [hd,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine mul_le_mul (h₃ x hu) ?_ (by positivity) (by positivity)
  refine (mul_le_mul (h₄ x hv) (h₅ x hv) (norm_nonneg _) (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ ha.le (by omega)

theorem Regular.quotient (hp : Regular P) (hP : Growth P) (hN : Growth N)
    (hs : Small (difference N P)) :
    ∃ R : ℝ, 0 < R ∧ ∃ u : ℂ → ℂ, AnalyticOnNhd ℂ u (ball 0 R) ∧
      TendstoUniformlyOn (fun n z => N n z / P n z) u atTop (ball 0 R) := by
  obtain ⟨s,q,hs,hq,hr,he⟩ := hs
  obtain ⟨b,hb,hb',hh⟩ := cube_above hq hr
  obtain ⟨r,hr,ht⟩ := hp b hb hb'
  let F := fun n z => N n z / P n z
  let S := ball (0:ℂ) (min r s)
  let D := fun n z => F (n+1) z - F n z
  have h₀ {n : ℕ} (hn : ∀ z : ℂ, ‖z‖ < r → b^n ≤ ‖P n z‖)
      (z : ℂ) (hz : z ∈ S) : P n z ≠ 0 :=
    norm_pos_iff.mp ((pow_pos hb _).trans_le (hn z (lt_min_iff.mp (mem_ball_zero_iff.mp hz)).1))
  have hd : ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ (F n) S := by
    filter_upwards [hP.holomorphic,hN.holomorphic,ht] with n h₁ h₂ h₃
    exact h₂.differentiableOn.div h₁.differentiableOn (h₀ h₃)
  have hD : ∀ᶠ n : ℕ in atTop, ∀ z ∈ S, ‖D n z‖ ≤ (q/b^3)^n := by
    filter_upwards [he, ht, (tendsto_add_atTop_nat 1).eventually ht,
      eventually_ge_atTop 1] with n hn h₁ h₂ h₃
    intro z hz
    obtain ⟨hz₁,hz₂⟩ := lt_min_iff.mp (mem_ball_zero_iff.mp hz)
    have ha : D n z = difference N P n z / (P n z * P (n+1) z) := by
      rw [show D n z = N (n+1) z / P (n+1) z - N n z / P n z by rfl,
        div_sub_div _ _ (h₀ h₂ z hz) (h₀ h₁ z hz),mul_comm (P (n+1) z), difference]
      ring
    rw [ha,norm_div,norm_mul,div_pow,← pow_mul]
    refine div_le_div₀ (by positivity) (hn z hz₂) (by positivity) ?_
    refine le_trans ?_ (mul_le_mul (h₁ z hz₁) (h₂ z hz₁) (by positivity) (norm_nonneg _))
    rw [← pow_add]
    exact pow_le_pow_of_le_one hb.le hb'.le (by omega)
  have huv := tendstoUniformlyOn_tsum_nat_eventually
    (summable_geometric_of_lt_one (by positivity : 0 ≤ q/b^3)
      ((div_lt_one (pow_pos hb 3)).mpr hh)) hD
  let u (z : ℂ) := (∑' n, D n z) + F 0 z
  have hu : TendstoUniformlyOn F u atTop S := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp huv ε hε] with n hn z hz
    have h := hn z hz
    rw [show ∑ i ∈ Finset.range n, D i z = F n z - F 0 z from
      Finset.sum_range_sub (fun i => F i z) n, dist_eq_norm] at h
    rw [dist_eq_norm]
    unfold u
    convert h using 2
    abel
  exact ⟨min r s,lt_min hr hs,u,
    (hu.tendstoLocallyUniformlyOn.differentiableOn hd isOpen_ball).analyticOnNhd isOpen_ball,hu⟩

theorem Normalized.analytic_ratio (hp : Normalized P) (hs : PressureSlope P) (hn : Growth N)
    {f : ℕ → ℝ → ℝ} {u : ℝ → ℝ} {R q C : ℝ} (hR : 0 < R) (hc : 0 ≤ C) (hq : 0 < q)
    (hr : q < 1) (he : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, |x| ≤ R → N n x = (f n x:ℂ)*P n x)
    (hg : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, |x| ≤ R → |f (n+1) x - f n x| ≤ C * q^n)
    (hu : ∀ x : ℝ, |x| ≤ R → Tendsto (fun n => f n x) atTop (𝓝 (u x))) :
    AnalyticAt ℝ u 0 := by
  have h := hp.difference_small hn hR hc hq hr he hg
  obtain ⟨r,hp',g,hg',ht⟩ := (hp.regular hs).quotient hp.entire hn h
  have ha : AnalyticAt ℝ g (Complex.ofRealCLM 0) :=
    (hg' _ (by simpa using hp')).restrictScalars
  refine ((Complex.reCLM.analyticAt _).comp (ha.comp (Complex.ofRealCLM.analyticAt 0))).congr ?_
  filter_upwards [ball_mem_nhds (0:ℝ) (lt_min hR hp')] with x hx
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (show |x| < min R r by simpa using hx)
  have h₃ := ht.tendsto_at (x := (x:ℂ)) (by simpa using h₂)
  have h₄ : Tendsto (fun n => (N n x / P n x).re) atTop (𝓝 (u x)) := by
    refine (hu x h₁.le).congr' ?_
    filter_upwards [he,hp.real] with n hn hh
    have hne : P n x ≠ 0 := fun h₀ => (hh x).2.ne' (by rw [h₀,Complex.zero_re])
    rw [hn x h₁.le, mul_div_cancel_right₀ _ hne,Complex.ofReal_re]
  exact tendsto_nhds_unique (Complex.continuous_re.continuousAt.tendsto.comp h₃) h₄

end Kpz.Yangian.Thermodynamic
