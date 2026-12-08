import Kpz.Transport.Exponents

/-! The low-frequency window and the charge spectral tail. -/
noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology
namespace Kpz.Transport

def waveLog (k : ℝ) := log (1 / Dk k)
def freqScale (k : ℝ) := (Dk k)^((3:ℝ)/2)
def window (A k : ℝ) := freqScale k * exp (A * Phi (waveLog k))
def freqMoment (μ : Measure ℝ) (p : ℝ) := ∫ ω, |ω|^p ∂μ

theorem Dk_tendsto_zero : Tendsto Dk (𝓝[≠] 0) (𝓝 0) := by
  simpa [Dk] using (Dk_continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))

theorem eventually_Dk_pos : ∀ᶠ k in 𝓝[≠] (0 : ℝ), 0 < Dk k := by
  have hv : ∀ᶠ k in 𝓝 (0 : ℝ), |k| < 1 := by
    simpa using (continuous_abs.tendsto (0 : ℝ)).eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hv] with k hk h
  have hp : 0 < |k| := abs_pos.mpr hk
  have h3 := pow_le_pow_left₀ hp.le h.le 2
  have hl := Dk_ge k (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h3 hp.le]

theorem waveLog_tendsto : Tendsto waveLog (𝓝[≠] (0:ℝ)) atTop := by
  have h : Tendsto Dk (𝓝[≠] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨Dk_tendsto_zero, eventually_Dk_pos⟩
  change Tendsto (fun k => log (1 / Dk k)) _ _
  simp only [one_div, log_inv]
  exact (tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp h))

theorem Dk_eq_exp {k : ℝ} (h : 0 < Dk k) : Dk k = exp (-waveLog k) := by
  simp [waveLog, one_div, log_inv, exp_log h]

theorem Dk_pow_exp {k : ℝ} (h : 0 < Dk k) (s : ℝ) : (Dk k)^s = exp (-s*waveLog k) := by
  rw [Dk_eq_exp h, ← exp_mul]; congr 1; ring

theorem tendsto_exp_loss {b : ℝ} (hb : 0 < b) (A : ℝ) :
    Tendsto (fun L => exp (-b*L + A*Phi L)) atTop (𝓝 0) := by
  apply tendsto_exp_atBot.comp
  apply tendsto_atBot_mono' (f₁ := fun L : ℝ => -(b/2)*L)
  · obtain ⟨L₀,h⟩ := Phi_little_o (div_pos (half_pos hb) (show 0 < |A|+1 by positivity))
    filter_upwards [eventually_ge_atTop L₀, eventually_ge_atTop (0:ℝ)] with L hL hL0
    have hh := h L hL
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hh
    have hg := mul_le_mul_of_nonneg_right (le_abs_self A) (Phi_nonneg L)
    nlinarith [Phi_nonneg L]
  · exact Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id

theorem tendsto_exp_growth {b : ℝ} (hb : 0 < b) (A : ℝ) :
    Tendsto (fun L => exp (b*L - A*Phi L)) atTop atTop := by
  have h0 : Tendsto (fun L => exp (-b*L + A*Phi L)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_exp_loss hb A, Eventually.of_forall (fun _ => exp_pos _)⟩
  have h := h0.inv_tendsto_nhdsGT_zero
  apply h.congr'
  filter_upwards with L
  change (exp (-b*L + A*Phi L))⁻¹ = _
  rw [← exp_neg]; congr 1; ring

theorem tail_probability (c : Consts) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : Chain c H) (k h : ℝ), 0 < h → h ≤ exp (-1) →
      ((X.S k) {ω : ℝ | h ≤ |ω|}).toReal ≤ C*(Dk k)^2*h^(-(4:ℝ)/3)*exp (C*Phi (log (1/h))) := by
  obtain ⟨C,hC,T⟩ := first_tail c
  refine ⟨C,hC,?_⟩
  intro H _ _ _ X k h hp he
  let ℓ := log (1/h)
  have hh : exp (-ℓ) = h := by simp [ℓ, one_div, log_inv, exp_log hp]
  have hℓ : 1 ≤ ℓ := by
    rw [← hh, exp_le_exp] at he
    linarith
  haveI := X.S_prob k
  have hi := integrable_abs_of_ward (X.I_univ k) (X.ward k)
  have hm : MeasurableSet {ω : ℝ | h ≤ |ω|} := measurableSet_le measurable_const continuous_abs.measurable
  have hu := T H X k ℓ hℓ
  rw [hh] at hu
  have hl : ((X.S k) {ω : ℝ | h ≤ |ω|}).toReal * h ≤ ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω| ∂X.S k := by
    calc _ = ∫ _ in {ω : ℝ | h ≤ |ω|}, h ∂X.S k := by rw [setIntegral_const, smul_eq_mul]; rfl
      _ ≤ _ := setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hm (fun _ hw => hw)
  have hr : h^(-(4:ℝ)/3)*exp (C*Phi ℓ)*h = exp (ℓ/3+C*Phi ℓ) := by
    conv_lhs => rw [← hh, ← exp_mul, ← exp_add, ← exp_add]
    congr 1; ring
  apply (le_of_mul_le_mul_right _ hp)
  calc _ ≤ C*(Dk k)^2*exp (ℓ/3+C*Phi ℓ) := hl.trans hu
    _ = _ := by rw [← hr]; dsimp [ℓ]; ring

theorem sharp_window (c : Consts) : ∃ A : ℝ, 0 ≤ A ∧ ∀ η : ℝ, 0 < η →
    ∀ᶠ k in 𝓝[≠] (0:ℝ), ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : Chain c H), (bd c.d-η)*freqScale k ≤ ∫ ω in {ω : ℝ | |ω| < window A k}, |ω| ∂X.S k := by
  obtain ⟨C,hC,T⟩ := first_tail c
  let A := 6*C+3
  have hA : 0 ≤ A := by dsimp [A]; linarith
  refine ⟨A,hA,?_⟩
  intro η hη
  let E := 10*sqrt 2 / ((c.d:ℝ)+1)
  have hsmall : Tendsto (fun L : ℝ => E*exp (-L/2)) atTop (𝓝 0) := by
    simpa [neg_div, div_eq_mul_inv, mul_comm, mul_left_comm] using (tendsto_exp_loss (show 0<(1:ℝ)/2 by norm_num) 0).const_mul E
  have hP : Tendsto Phi atTop atTop := (tendsto_atTop.2 fun b => by
    filter_upwards [eventually_ge_atTop (2*(max 0 b)^2)] with L hL
    exact (le_max_right _ _).trans (Phi_ge (le_max_left _ _) hL))
  have hsmall' : Tendsto (fun L : ℝ => C*exp (-Phi L)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hP)).const_mul C
  obtain ⟨L₀,h₀⟩ := Phi_little_o (div_pos (by norm_num : (0:ℝ)<1/2) (show 0<A+1 by linarith))
  filter_upwards [eventually_Dk_pos, Dk_tendsto_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/400)),
    waveLog_tendsto.eventually_ge_atTop (max 2 L₀),
    (hsmall.comp waveLog_tendsto).eventually (gt_mem_nhds (half_pos hη)),
    (hsmall'.comp waveLog_tendsto).eventually (gt_mem_nhds (half_pos hη))] with k hD h400 hL hs hs'
  intro H _ _ _ X
  let L := waveLog k
  have hL0 : 0 ≤ L := by have := (le_max_left _ _).trans hL; change 2 ≤ waveLog k at this; linarith
  have hΦ := Phi_nonneg L
  let ℓ := 3/2*L - A*Phi L
  have hℓ : 1 ≤ ℓ := by
    have hi := h₀ L ((le_max_right _ _).trans hL)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at hi
    have := (le_max_left _ _).trans hL
    dsimp only [ℓ]
    change 2 ≤ L at this
    nlinarith
  have hf : Phi ℓ ≤ 2*Phi L := (Phi_mono (by linarith) (show ℓ ≤ 2*L by dsimp [ℓ]; nlinarith [mul_nonneg hA hΦ])).trans (Phi_two_mul hL0)
  have he : freqScale k = exp (-(3/2)*L) := Dk_pow_exp hD _
  have he2 : (Dk k)^2 = exp (-(3/2)*L)*exp (-L/2) := by
    rw [Dk_eq_exp hD, sq, ← exp_add, ← exp_add]; congr 1; dsimp [L]; ring
  have hw : window A k = exp (-ℓ) := by rw [window, he, ← exp_add]; congr 1; dsimp [ℓ,L]; ring
  haveI := X.S_prob k
  obtain ⟨s,hs1,u,hu⟩ := floorRHS_lower c.d k hD h400.le
  have hfloor := hu.trans (floor_exact c H X k s u hs1)
  have hsqrt : sqrt (Dk k)^3 = freqScale k := by
    rw [sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hD.le]; norm_num [freqScale]
  rw [hsqrt] at hfloor
  have htail := T H X k ℓ hℓ
  rw [← hw] at htail
  have htail' : ∫ ω in {ω : ℝ | window A k ≤ |ω|}, |ω| ∂X.S k ≤ freqScale k*(C*exp (-Phi L)) := by
    refine htail.trans ?_
    rw [he2, he]
    have hnew : -L/2+(ℓ/3+C*Phi ℓ) ≤ -Phi L := by
      have := mul_le_mul_of_nonneg_left hf hC
      dsimp [ℓ,A]; linarith
    have hh := exp_le_exp.mpr hnew
    rw [exp_add] at hh
    have := mul_le_mul_of_nonneg_left hh (mul_nonneg hC (exp_pos (-(3/2)*L)).le)
    convert this using 1 <;> ring
  have hm : MeasurableSet {ω : ℝ | |ω| < window A k} := measurableSet_lt continuous_abs.measurable measurable_const
  have hsplit := integral_add_compl hm (integrable_abs_of_ward (X.I_univ k) (X.ward k))
  have hc : {ω : ℝ | |ω| < window A k}ᶜ = {ω : ℝ | window A k ≤ |ω|} := by ext; simp
  rw [hc] at hsplit
  change E * exp (-L/2) < η/2 at hs
  change C * exp (-Phi L) < η/2 at hs'
  have hsf := (exp_pos (-(3/2)*L)).le
  have ht₁ := mul_le_mul_of_nonneg_left hs.le hsf
  have ht₂ := mul_le_mul_of_nonneg_left hs'.le hsf
  change bd c.d*freqScale k-E*(Dk k)^2 ≤ ∫ ω, |ω| ∂X.S k at hfloor
  rw [he2,he] at hfloor
  rw [he] at htail' ⊢
  linarith
end Kpz.Transport
