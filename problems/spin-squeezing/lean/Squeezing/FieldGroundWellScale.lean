module

public import Squeezing.FieldGroundWellOrder

@[expose] public section

/-!
# Classification of scalable squeezing at prescribed fields

Eliminating the target sequence gives a single asymptotic upper
criterion and the parity-dependent lower bound.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators Exchange Conjecture Axial Filter
open scoped InnerProductSpace Topology

variable {f : Family} {a c h p : ℕ → ℝ} {L : ℝ}

def wellRatio (f : Family) (a c h : ℕ → ℝ) (k : ℕ) : ℝ :=
  h k / (a k*f.sites k+c k*(f.sites k:ℝ)^2)

theorem WellFamily.big_scale (w : WellFamily f a c L) :
    ∀ᶠ k in atTop, 0 < a k*f.sites k+c k*(f.sites k:ℝ)^2 := by
  filter_upwards [w,family_nonempty f] with k hk hn
  obtain ⟨ha,hc,hac,_⟩ := hk.control
  rcases eq_or_lt_of_le ha with h₀|hp
  · have hc' : 0 < c k := by linarith only [h₀,hac]
    positivity
  positivity

theorem WellRange.vanishes (hr : WellRange f a c h p) (w : WellFamily f a c L)
    (hh : ∀ᶠ k in atTop, 0 < h k) (ht : Tendsto p atTop (𝓝 0)) :
    Tendsto (wellRatio f a c h) atTop (𝓝 0) := by
  obtain ⟨_,A,_,hA,hr⟩ := hr
  have hu : Tendsto (fun k => A*(p k)^2) atTop (𝓝 0) := by
    simpa using! (ht.pow 2).const_mul A
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [hh,w.big_scale] with k h₁ h₂
    exact div_nonneg h₁.le h₂.le
  filter_upwards [w,w.big_scale,hr,ht.eventually (gt_mem_nhds zero_lt_one)]
    with k hw hs hk hp
  have h₁ : (p k)^3 ≤ (p k)^2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) hp.le
  have h₂ := hk.2
  unfold wellRatio
  rw [div_le_iff₀ hs]
  unfold ceiling at h₂
  have hc := hw.control.2.1
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ A*c k*(f.sites k:ℝ)^2 by positivity)]

theorem WellFamily.scalable_iff (w : WellFamily f a c L)
    (hh : ∀ᶠ k in atTop, 0 < h k) :
    ScalableAt f h ↔ Tendsto (wellRatio f a c h) atTop (𝓝 0) ∧
      ∃ β : ℝ, 0 < β ∧ ∀ᶠ k in atTop, Odd (f.sites k) ∨ β*(a k+c k) ≤ h k*f.sites k := by
  constructor
  · intro hw
    obtain ⟨p,ht,hp,hg⟩ := hw.target
    have hr := hg.wellRange w hh hp ht
    refine ⟨hr.vanishes w hh ht,?_⟩
    obtain ⟨β,_,hβ,_,hr⟩ := hr
    exact ⟨β,hβ,hr.mono fun _ h => h.1⟩
  rintro ⟨ht,β,hβ,hl⟩
  let p (k : ℕ) := Real.sqrt (Real.sqrt (wellRatio f a c h k)) + 1/(f.sites k:ℝ)
  have hpt : Tendsto p atTop (𝓝 0) := by
    simpa [p] using! ht.sqrt.sqrt.add (inverse_volume f)
  have hp : ∀ᶠ k in atTop, 1 ≤ f.sites k*p k := by
    filter_upwards [family_nonempty f] with k hn
    exact (div_le_iff₀' hn).mp (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have hw : WellRange f a c h p := by
    refine ⟨β,1,hβ,zero_lt_one,?_⟩
    filter_upwards [hl,w,w.big_scale,hh,hpt.eventually (gt_mem_nhds zero_lt_one),
      family_nonempty f] with k hkl hk hs hkh hkp hn
    refine ⟨hkl,?_⟩
    obtain ⟨ha,hc,_,_⟩ := hk.control
    have h₁ : Real.sqrt (Real.sqrt (wellRatio f a c h k)) ≤ p k :=
      le_add_of_nonneg_right (by positivity)
    have h₂ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h₁ 2
    rw [Real.sq_sqrt (Real.sqrt_nonneg _)] at h₂
    have h₃ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h₂ 2
    rw [wellRatio,Real.sq_sqrt (div_pos hkh hs).le,div_le_iff₀ hs] at h₃
    have h₀ : 0 ≤ p k := (Real.sqrt_nonneg _).trans h₁
    have h₄ : (p k)^2*(p k)^2 ≤ (p k)^3 := by
      linarith only [mul_le_of_le_one_right (show 0 ≤ (p k)^3 by positivity) hkp.le]
    have h₅ : (p k)^3 ≤ (p k)^2 := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (sq_nonneg _) hkp.le
    unfold ceiling
    linarith only [h₃,mul_le_mul_of_nonneg_left (h₄.trans h₅)
      (show 0 ≤ a k*f.sites k by positivity),mul_le_mul_of_nonneg_left h₄
      (show 0 ≤ c k*(f.sites k:ℝ)^2 by positivity)]
  exact (hw.entire w hh hp).some.scalable hpt

end Squeezing.FieldGround
