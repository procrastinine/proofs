module

public import Kpz.Profile.WaveMomentumGreen
public import Kpz.Profile.WaveMomentumSpatial

/-!
# A static test of the Green coordinates

The observation at a given offset uses two signed lists. Their time
coefficients are zero and one. The spatial error, the attenuation and
the change of smoothing kernel are tested on fixed bands of momenta.
The remaining time error follows from the clock estimate.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Clock.Data

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} {d x t : ℝ}
    {Ψ : ℝ → ℝ → ℝ → ℝ}

/-- Twice the loss of real part after averaging the signed lists. -/
def damped (a p w : ℝ) := 2*(1-exp (-a)*cos (p-w))

private lemma damped_same {a : ℝ} (ha : 0 ≤ a) (p q w v : ℝ) :
    |damped a p w - ‖phase q - phase v‖^2| ≤
      2*(a+|p-q|) + 4*min 1 |w-v| := by
  have ha' : |1-exp (-a)| ≤ a := by
    rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)))]
    linarith only [add_one_le_exp (-a)]
  have h₁ : |damped a p w - ‖phase p - phase w‖^2| ≤ 2*a := by
    rw [damped,chord,show 2*(1-exp (-a)*cos (p-w)) - (2-2*cos (p-w)) =
      2*((1-exp (-a))*cos (p-w)) by ring,abs_mul,abs_mul,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ha') (by norm_num)
  have h₂ : |‖phase p - phase w‖^2 - ‖phase q - phase w‖^2| ≤ 2*|p-q| := by
    rw [chord,chord,show 2-2*cos (p-w) - (2-2*cos (q-w)) =
      -(2*(cos (p-w)-cos (q-w))) by ring,abs_neg,abs_mul,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have h := Real.abs_cos_sub_cos_le (p-w) (q-w)
    rw [sub_sub_sub_cancel_right] at h
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have h₃ := chord_difference q w v
  rw [abs_sub_comm v w] at h₃
  rw [mul_add]
  exact (abs_sub_le _ (‖phase q - phase w‖^2) _).trans (add_le_add
    ((abs_sub_le _ (‖phase p - phase w‖^2) _).trans (add_le_add h₁ h₂)) h₃)

private lemma damped_error {a : ℝ} (ha : 0 ≤ a) (p q w r v : ℝ) :
    |damped a p w - ‖phase q - phase v‖^2| ≤
      2*(a+|p-q|+|w-r|) + 4*min 1 |r-v| := by
  have h := damped_same ha (p-(w-r)) q r v
  rw [show damped a (p-(w-r)) r = damped a p w by
    unfold damped; rw [show p-(w-r)-r = p-w by ring]] at h
  have hp := abs_sub (p-q) (w-r)
  rw [show p-q-(w-r) = p-(w-r)-q by ring] at hp
  linarith only [h,hp]

private lemma damped_bounded {a : ℝ} (ha : 0 ≤ a) (p q w v : ℝ) :
    |damped a p w - ‖phase q - phase v‖^2| ≤ 4 := by
  have hb : |exp (-a)*cos (p-w)| ≤ 1 := by
    rw [abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)).trans
      (exp_le_one_iff.mpr (by linarith))
  rw [damped,chord,abs_le]
  constructor <;> linarith only [abs_le.mp hb,abs_le.mp (abs_cos_le_one (q-v))]

/-- On a fixed momentum band the sum of the local errors must
have vanishing integral. The majorant can also be specified outside the
band, where no lower bound beyond nonnegativity is used. -/
def LocalError (D : Cut Ω) (cost : ℝ → Ω → ℝ) : Prop :=
  ∀ M : ℝ, 1 ≤ M → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∃ E : Ω → ℝ, Integrable E D.ν ∧
      (∀ y, 0 ≤ E y) ∧ (∀ y, |D.p 0 y| ≤ M → cost e y ≤ E y) ∧
      (∫ y, E y ∂D.ν) < δ

/-- At a fixed spatial offset the data consist of the spatial coordinate,
the signed Poisson average and its attenuation. The derivative used by
the lists can use a different smoothing kernel from the clock. Their
agreement is required only on bounded bands as the scale tends to zero. -/
structure Green (H : Data D d) (Ψ : ℝ → ℝ → ℝ → ℝ) (x : ℝ) where
  position : ℝ → Ω → ℝ
  derivative : ℝ → Ω → ℝ
  attenuation : ℝ → ℝ → Ω → ℝ
  small : ∀ t : ℝ, t = 0 ∨ t = 1 →
    LocalError D (fun e y => attenuation e t y + |x*position e y - x*D.p 0 y| +
      |t*derivative e y - t*H.r e 0 y|)
  static : ∀ t : ℝ, t = 0 ∨ t = 1 → ∀ᶠ e : ℝ in 𝓝[>] 0,
    let f := fun y => damped (attenuation e t y) (x*position e y) (t*derivative e y)
    (∀ y, 0 ≤ attenuation e t y) ∧ Integrable f D.ν ∧ (∫ y, f y ∂D.ν) = 2*Ψ e (-x) t

namespace Green

variable {H : Data D d}

theorem observe (h : H.Green Ψ x) (hd : 0 < d) (ht : t = 0 ∨ t = 1)
    (hi : Integrable (fun y => ‖D.space x y - phase (t*D.ω y)‖^2) D.ν) :
    Tendsto (fun e => 2*Ψ e (-x) t) (𝓝[>] 0)
      (𝓝 (∫ y, ‖D.space x y - phase (t*D.ω y)‖^2 ∂D.ν)) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  let M := max 1 (64/δ)
  have hm : 1 ≤ M := le_max_left _ _
  have hM : 0 < M := zero_lt_one.trans_le hm
  have hmt : 4/M ≤ δ/16 := by
    have hb := (div_le_iff₀ hδ).mp (show 64/δ ≤ M from le_max_right _ _)
    rw [div_le_iff₀ hM]
    linarith
  obtain ⟨h₀,h₁⟩ := H.outside M hm
  filter_upwards [h.static t ht, h.small t ht M hm (δ/8) (by positivity),
    H.green_velocity hd (show 0 < δ/16 by positivity)] with e he hE hV
  obtain ⟨ha,hf,hc⟩ := he
  obtain ⟨E,hE,hE₀,hE₁,hE₂⟩ := hE
  obtain ⟨V,hV,hV₁,hV₂⟩ := hV
  have hV₀ (y : Ω) : 0 ≤ V y :=
    (le_min zero_le_one (abs_nonneg _)).trans (hV₁ y)
  have h₂ : Integrable (fun y => 2*E y + 4*V y) D.ν :=
    (hE.const_mul _).add (hV.const_mul _)
  have h₃ : Integrable (fun y => 2*E y + 4*V y + 4*tail D M y) D.ν :=
    h₂.add (h₀.const_mul _)
  rw [dist_eq_norm,← hc,← integral_sub hf hi]
  refine (norm_integral_le_of_norm_le h₃ ?_).trans_lt ?_
  · refine .of_forall fun y => ?_
    rw [Real.norm_eq_abs]
    by_cases hy : |D.p 0 y| ≤ M/2
    · simp only [tail,ite_eq_left hy,mul_zero,add_zero]
      refine (damped_error (ha y) _ _ _ (t*H.r e 0 y) _).trans (add_le_add
        (mul_le_mul_of_nonneg_left (hE₁ y (by linarith)) (by norm_num))
        (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
      rcases ht with rfl | rfl
      · simpa using hV₀ y
      simpa using hV₁ y
    simp only [tail,ite_eq_right hy,mul_one]
    exact (damped_bounded (ha y) _ _ _ _).trans (le_add_of_nonneg_left
      (add_nonneg (mul_nonneg (by norm_num) (hE₀ y)) (mul_nonneg (by norm_num) (hV₀ y))))
  · rw [integral_add h₂ (h₀.const_mul _),integral_add (hE.const_mul _) (hV.const_mul _),
      integral_const_mul,integral_const_mul,integral_const_mul]
    linarith only [h₁,hmt,hE₂,hV₂,hδ]

theorem one (h : H.Green Ψ x) (hd : 0 < d) (hf : D.Finite) :
    Tendsto (fun e => 2*Ψ e (-x) 1) (𝓝[>] 0) (𝓝 (D.limitNorm x ^ 2)) := by
  have hi := (memLp_two_iff_integrable_sq_norm (hf.1 x).aestronglyMeasurable).mp (hf.1 x)
  rw [Cut.limitNorm,second_norm (hf.1 x)]
  simpa only [one_mul,Pi.sub_apply,Cut.velocity,Function.comp_apply] using
    h.observe hd (Or.inr rfl : (1:ℝ) = 0 ∨ (1:ℝ) = 1)
      (by simpa only [one_mul,Pi.sub_apply,Cut.velocity,Function.comp_apply] using hi)

theorem zero (h : H.Green Ψ x) (hd : 0 < d)
    (hm : ∀ u, Measurable (D.p u)) (hs : ScaleLaw D) (hc : UnitCost D) :
    Tendsto (fun e => 2*Ψ e (-x) 0) (𝓝[>] 0) (𝓝 |x|) := by
  obtain ⟨hi,he⟩ := single_abs hm hs hc x
  have hf (y : Ω) : ‖D.space x y - phase (0*D.ω y)‖^2 = ‖1-phase (x*D.p 0 y)‖^2 := by
    rw [zero_mul,norm_sub_rev,show phase 0 = 1 by simp [phase],Cut.space]
  rw [← he]
  simpa only [hf] using h.observe hd (Or.inl rfl : (0:ℝ) = 0 ∨ (0:ℝ) = 1)
    (by simpa only [hf] using hi)

/-- The limit of the two classical list averages determines the excess
over the static height. The sign in the spatial argument reflects the
choice of the incoming translation generator. -/
theorem profile (h : H.Green Ψ x) (hd : 0 < d) (hf : D.Finite)
    (hm : ∀ u, Measurable (D.p u)) (hs : ScaleLaw D) (hc : UnitCost D)
    {z : ℝ} (hz : Tendsto (fun e => 2*(Ψ e (-x) 1 - Ψ e (-x) 0)) (𝓝[>] 0) (𝓝 z)) :
    |x| + z = D.limitNorm x ^ 2 := by
  have h₁ := (h.one hd hf).sub (h.zero hd hm hs hc)
  simp only [mul_sub] at hz
  rw [tendsto_nhds_unique hz h₁]
  ring

end Green

end Kpz.Profile.UniformColour.Certificate.Clock.Data
