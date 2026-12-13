module

public import Squeezing.PolarizationWeakTransfer

@[expose] public section

/-!
# The best inverse cost tends to zero below the transition
-/

noncomputable section
namespace Squeezing.Polarization
open ChainOperators Mixed MixedNoise OAT CubicTime PairNoise
open GraphCost (compactness particles_top)
open Filter
open scoped Topology

variable {m : ℕ} {σ : Op (m+2)} {b t r C d e W y z u q : ℝ}
variable {n : ℕ → ℕ} {ρ : ∀ k, Op (n k+2)} {p s R : ℕ → ℝ} {K : ℝ}

def TenthBound (n : ℕ → ℕ) (R : ℕ → ℝ) : Prop :=
  ∃ B : ℝ, ∀ᶠ k in atTop, 0 ≤ R k ∧ R k / (particles (n k))^(1/10:ℝ) ≤ B

def Tenth (n : ℕ → ℕ) (R : ℕ → ℝ) : Prop :=
  (∀ᶠ k in atTop, 0 ≤ R k) ∧
  Tendsto (fun k => R k / (particles (n k))^(1/10:ℝ)) atTop (𝓝 0)

theorem Tenth.bounded (h : Tenth n R) : TenthBound n R :=
  ⟨1,h.1.and (h.2.eventually_le_const zero_lt_one)⟩

theorem Tenth.comp {φ : ℕ → ℕ} (h : Tenth n R) (hφ : Tendsto φ atTop atTop) :
    Tenth (n ∘ φ) (R ∘ φ) := ⟨hφ.eventually h.1,h.2.comp hφ⟩

theorem TenthBound.comp {φ : ℕ → ℕ} (h : TenthBound n R) (hφ : Tendsto φ atTop atTop) :
    TenthBound (n ∘ φ) (R ∘ φ) := by
  obtain ⟨B,hB⟩ := h
  exact ⟨B,hφ.eventually hB⟩

theorem TenthBound.margin_limit (h : TenthBound n R) (hn : Tendsto n atTop atTop)
    (hp : Tendsto (fun k => scaledInput (n k) (p k)) atTop (𝓝 0)) (C : ℝ) :
    Tendsto (fun k => margin (n k) (p k) (R k) C) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := h
  have hh := (tendsto_const_nhds (x:=B)).div_atTop ((tendsto_rpow_atTop
    (by norm_num : (0:ℝ)<1/10)).comp (particles_top hn))
  have hr : Tendsto (fun k => R k / fifth (n k)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hh
    · filter_upwards [hB] with k hk
      exact div_nonneg hk.1 (fifth_pos _).le
    filter_upwards [hB] with k hk
    have hx := size_pos (n k)
    have hg := div_le_div_of_nonneg_right hk.2
      (Real.rpow_pos_of_pos hx (1/10:ℝ)).le
    rw [div_div,←Real.rpow_add hx,show (1/10:ℝ)+1/10=1/5 by norm_num] at hg
    exact hg
  have hl := hp.add (hr.const_mul C)
  rw [mul_zero,add_zero] at hl
  exact hl.congr fun k => by rw [margin,mul_div_assoc]

theorem Reading.weak_limit (h : Reading ρ p s R)
    (hs : ∀ᶠ k in atTop, magnetization (ρ k)^2 ≤ p k^2 * spinDet (ρ k))
    (hr : TenthBound n R) (hb : ∀ᶠ k in atTop, |s k/Real.sqrt (particles (n k))| ≤ C)
    (hp : Tendsto (fun k => scaledInput (n k) (p k)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, GainBound (ρ k) ε := by
  apply compactness hb
  intro φ hφ U ht
  obtain ⟨d,hd,hi⟩ := cubic_lower (n:=n ∘ φ) (s:=s ∘ φ) (h.size.comp hφ) ht
  have hm := hr.margin_limit h.size hp C
  have hl := (hm.pow 2).const_mul (7+5/(d/2)^2)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at hl
  obtain ⟨B,hB⟩ := hr
  have hh := hp.const_mul B
  rw [mul_zero] at hh
  have he := h.range.and (h.finite.and (hs.and (hb.and hB)))
  have ha := (hh.eventually_le_const (half_pos hd)).and
      ((hl.eventually_le_const hε).and (hm.eventually_le_const zero_lt_one))
  filter_upwards [hi,hφ.eventually he,hφ.eventually ha] with k hk h' he'
  obtain ⟨⟨hw,hu⟩,hf,hs',hb',hr',hB'⟩ := h'
  have hi' := hk _ hw.le hu
  exact GainBound.mono hf.centered (ceiling hf hw hs' hd hr' hb' hi' he'.2.2
    ((mul_le_mul_of_nonneg_right hB' (input_pos _ hw).le).trans he'.1)) he'.2.1

theorem Reading.no_gain (h : Reading ρ p s R)
    (hs : ∀ᶠ k in atTop, magnetization (ρ k)^2 ≤ p k^2 * spinDet (ρ k))
    (hr : TenthBound n R) (hb : ∀ᶠ k in atTop, |s k/Real.sqrt (particles (n k))| ≤ C)
    (hp : Tendsto (fun k => scaledInput (n k) (p k)) atTop (𝓝 0)) :
    ¬ Vanishing ρ := by
  rintro ⟨q,hq,hw⟩
  obtain ⟨k,hk,hw',he⟩ := ((h.weak_limit hs hr hb hp zero_lt_one).and
    (hw.and (hq.eventually_lt_const zero_lt_one))).exists
  exact he.not_ge (by simpa using hk _ hw')

end Squeezing.Polarization
