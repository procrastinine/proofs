module

public import Kpz.Profile.WaveUniformChain
public import Kpz.Profile.WaveUniformIntermediate

/-!
# Phase cancellation on one mesh square

The two rapidities at a mesh square have the same duration. Scaling
turns their phase difference into a centred measurement at a small
step. Comparing this step with a fixed one only uses the angular law
where its total clock fits below the number of colours.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory
open scoped ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Angular

open Clock

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} {u n a s h : ℝ}

lemma fixed_phase (hm : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D)
    (hc : UnitCost D) (b : ℝ) :
    lpNorm (1 - centre D b (1/10^9) 0) 2 D.ν ≤ 64000 := by
  let H : ℝ := 1/10^9
  let f := fun t y => phase (10^9 * D.p t y)
  have hf (t : ℝ) : Measurable (f t) := by unfold f phase; fun_prop
  have h₁ (t : ℝ) : (∫ y, ‖(1 - f t) y‖ ^ 2 ∂D.ν) = 10^9 :=
    single hm hs hc t (by norm_num)
  have h₂ (t : ℝ) : MemLp (1-f t) 2 D.ν :=
    (memLp_two_iff_integrable_sq_norm
      (measurable_const.sub (hf t)).aestronglyMeasurable).mpr
      (Integrable.of_integral_ne_zero ((h₁ t).trans_ne (by norm_num)))
  have h₃ (t : ℝ) : lpNorm (1-f t) 2 D.ν ≤ 32000 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [second_norm (h₂ t),h₁ t]
    norm_num
  have he : centre D b (1/10^9) 0 = f (b+H/2)/f (b-H/2) := by
    funext y
    simp only [centre,Pi.div_apply,f,H,phase,← Complex.exp_sub]
    congr 1
    push_cast
    ring
  rw [he,ratio _ (hf _) (hf _) (fun _ => Complex.norm_exp_I_mul_ofReal _)]
  rw [show f (b+H/2)-f (b-H/2) = (1-f (b-H/2))-(1-f (b+H/2)) by abel]
  exact (lpNorm_sub_le (h₂ _) (by norm_num)).trans
    (by linarith only [h₃ (b-H/2),h₃ (b+H/2)])

theorem Law.small_phase (hl : Law D n) (hn : Large n) (hc₀ : Segment.CellControl D n) (hm : ∀ t, Measurable (D.p t))
    (hs : ScaleLaw D) (hc : UnitCost D) (b : ℝ)
    (hu : 0 < u) (ht : u ≤ 1/10^9) (hw : 10^10 ≤ n*u) :
    lpNorm (1-centre D b u 0) 2 D.ν ≤ 128*(log (2*n)/575) := by
  let H : ℝ := 1/10^9
  let R : ℝ := 1000
  have hh : 0 < H := by norm_num [H]
  have hn₀ := hn.positive
  have hk : H*R ≤ 1/500 := by norm_num [H,R]
  have hr : u/H ∈ Ioc (0:ℝ) 1 := ⟨by positivity,div_le_one_of_le₀ ht hh.le⟩
  have ha : 21*R^2/H*(Weights.first (u/H)).mass ≤ n/100 := by
    have hj := Weights.first_mass hr
    rw [le_div_iff₀ hr.1] at hj
    refine (mass hh hr.1 (R:=R) (w:=Weights.first (u/H)) (k:=42) (by linarith only [hj])).trans ?_
    rw [mul_div_cancel₀ _ hh.ne',div_le_iff₀ hu]
    unfold R
    linarith only [hw]
  have hz := hl H R (n/100) b 0 hh le_rfl le_rfl hk le_rfl (by norm_num)
    _ (Weights.first_valid ⟨hr.1,by linarith only [hr.2]⟩) ha
  have hd := Weights.first_drift ((pow_le_one₀ hr.1.le hr.2).trans (by norm_num) : (u/H)^2 ≤ 2)
    (t:=H*R) ⟨by unfold R; positivity,hk⟩
  simp only [Weights.combination,Weights.first,pow_one,pow_zero,mul_one,
    mul_div_cancel₀ _ hh.ne'] at hz
  rw [ratio _ (measurable_centre hm _ _ _) (measurable_centre hm _ _ _)
    (norm_centre _ _ _ _)] at hz
  have hlog := Real.log_le_log (by positivity : 0 < n/100)
    (show n/100 ≤ 2*n by linarith only [hn₀])
  have hlog' := Real.log_le_log hn₀ (show n ≤ 2*n by linarith only [hn₀])
  have hi := (centre_unit hm hs hc b hh (le_refl (0:ℝ)) (by norm_num)).finite
  rw [show 1 - centre D b u 0 = (1-centre D b H 0) +
      (centre D b H 0 - centre D b u 0) by abel]
  refine (lpNorm_add_le hi (by norm_num)).trans ?_
  have he := hc₀ b
  unfold Weights.first at hd
  unfold H R at *
  linarith only [he,hz,hd,hlog,hlog',hn.log_bound]

lemma scaled_pair (hm : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D)
    (hf : D.Finite) (hu : 0 < u) (ht : u ≤ 1) (ha : 0 < a)
    (he : a*u=h) (he' : a^2=s*u) :
    lpNorm ((fun y => phase (s*D.p h y)) - (fun y => phase (s*D.p 0 y))) 2 D.ν =
      a*lpNorm (1-centre D (u/2) u 0) 2 D.ν := by
  have hw : ∀ y, ‖phase (s*D.p 0 y)‖ = 1 := fun _ => Complex.norm_exp_I_mul_ofReal _
  have h₁ (t : ℝ) : Measurable (fun y => phase (s*D.p t y)) := by unfold phase; fun_prop
  rw [← ratio _ (h₁ h) (h₁ 0) hw]
  have hi := (transported ha hm hs hf 0 0 hu ht).2
  have hh (y : Ω) : (a^2 * D.p (0+a*u) y - a^2 * D.p 0 y)/u = s*D.p h y - s*D.p 0 y := by
    rw [zero_add,he,he']
    field_simp
  have hc : D.norm u 0 = lpNorm (1-centre D (u/2) u 0) 2 D.ν := by
    rw [Cut.norm]
    congr 1
    funext y
    simp [Cut.shifted,Cut.space,Cut.slope,centre,show u/2+u/2=u by ring,phase]
  rw [← hc,← hi]
  congr 1
  funext y
  simp only [Pi.sub_apply,Pi.one_apply,Pi.div_apply,Function.comp_apply,zero_mul,hh]
  simp [phase,Complex.exp_sub,mul_sub]

theorem Law.cell_phase (hl : Law D n) (hn : Large n) (hc₀ : Segment.CellControl D n) (hm : ∀ t, Measurable (D.p t))
    (hs : ScaleLaw D) (hc : UnitCost D) (hf : D.Finite) (hu : 0 < u)
    (ht : u ≤ 1/10^9) (hw : 10^10 ≤ n*u) (hh : 0 < h) (hs₀ : 0 < s)
    (he : s*u^3=h^2) :
    lpNorm ((fun y => phase (s*D.p h y)) - (fun y => phase (s*D.p 0 y))) 2 D.ν ^ 2 ≤
      16384*s*u*(log (2*n)/575)^2 := by
  have h₁ : (h/u)^2=s*u := by
    rw [div_pow,← he]
    field_simp
  rw [scaled_pair hm hs hf hu (by linarith only [ht]) (div_pos hh hu)
    (div_mul_cancel₀ _ hu.ne') h₁,mul_pow,h₁]
  have h₂ := pow_le_pow_left₀ lpNorm_nonneg (hl.small_phase hn hc₀ hm hs hc (u/2) hu ht hw) 2
  rw [mul_pow] at h₂
  linarith only [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ s*u)]

end Kpz.Profile.UniformColour.Certificate.Angular
