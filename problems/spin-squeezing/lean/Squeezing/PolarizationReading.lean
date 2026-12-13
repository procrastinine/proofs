module

public import Squeezing.PolarizationIdeal
public import Squeezing.PolarizationGain

@[expose] public section

/-!
# Polarization and charge response at vanishing contrast
-/

noncomputable section
namespace Squeezing.Polarization
open ChainOperators Mixed MixedNoise OAT CubicTime PairNoise
open GraphCost (compactness particles_top)
open Filter
open scoped Topology


structure Reading {n : ℕ → ℕ} (ρ : ∀ k, Op (n k+2)) (p s R : ℕ → ℝ) : Prop where
  size : Tendsto n atTop atTop
  range : ∀ᶠ k in atTop, 0 < p k ∧ p k ≤ 1
  finite : ∀ᶠ k in atTop, ProductCost.Transfer (ρ k) (p k) (s k) (R k)

/-- The departure of the drift from a uniform twist has to be small compared
with the cube root of the initial signal in shot-noise units. -/
structure Regime (n : ℕ → ℕ) (p R : ℕ → ℝ) : Prop where
  growth : Tendsto (fun k => radius (n k) (p k)) atTop atTop
  small : Tendsto (fun k => R k/radius (n k) (p k)) atTop (𝓝 0)

def slope (m : ℕ) (t : ℝ) :=
  ((m:ℝ)+1)/particles m * Real.sinc (t/particles m) * Real.cos (t/particles m)^m

theorem exact_slope (m : ℕ) (t b : ℝ) :
    Mixed.shear m b (t/particles m) = b*t*slope m t := by
  rw [Mixed.shear,Diffusive.sine,slope]
  ring

variable {n : ℕ → ℕ} {ρ : ∀ k, Op (n k+2)} {p s R : ℕ → ℝ} {K C a : ℝ}

theorem slope_limit (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun k => s k/Real.sqrt (particles (n k))) atTop (𝓝 K)) :
    Tendsto (fun k => slope (n k) (s k)) atTop (𝓝 (Real.exp (-K^2/2))) := by
  have h := ((Diffusive.proportion hn 1).mul (Diffusive.sinc_limit hn ht 1)).mul
    (Diffusive.cosine hn ht 1)
  simpa only [slope,one_mul] using h

theorem Regime.comp (h : Regime n p R) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Regime (n ∘ φ) (p ∘ φ) (R ∘ φ) :=
  ⟨h.growth.comp hφ,h.small.comp hφ⟩

theorem Regime.precision (h : Regime n p R) (hp : ∀ᶠ k in atTop, 0 ≤ p k) :
    Tendsto (fun k => R k/(p k*Real.sqrt (particles (n k)))) atTop (𝓝 0) := by
  have hh := h.small.div_atTop (h.growth.atTop_mul_atTop₀ h.growth)
  apply hh.congr'
  filter_upwards [hp] with k hk
  rw [div_div,←rad_cube _ hk]
  ring

namespace Reading

variable (h : Reading ρ p s R)
include h

theorem comp {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Reading (n:=n ∘ φ) (fun k => ρ (φ k)) (p ∘ φ) (s ∘ φ) (R ∘ φ) :=
  ⟨h.size.comp hφ,hφ.eventually h.range,hφ.eventually h.finite⟩

theorem positive : ∀ᶠ k in atTop, 0 < p k := h.range.mono fun _ hk => hk.1

theorem nonnegative : ∀ᶠ k in atTop, 0 ≤ p k := h.positive.mono fun _ hk => hk.le

theorem centered : ∀ᶠ k in atTop, Centered (ρ k) := h.finite.mono fun _ hk => hk.centered

variable (hr : Tendsto (fun k => R k/(p k*Real.sqrt (particles (n k)))) atTop (𝓝 0))
    (ht : Tendsto (fun k => s k/Real.sqrt (particles (n k))) atTop (𝓝 K))
include hr ht

theorem contrast : Tendsto (fun k => magnetization (ρ k)/p k) atTop (𝓝 (Real.exp (-K^2/2))) := by
  have he := ht.abs.mul hr
  rw [mul_zero] at he
  have hi := Diffusive.polarization_limit h.size ht 1
  rw [one_mul] at hi
  apply close_limit hi he
  filter_upwards [h.finite,h.positive] with k hk hp
  have hn := size_pos (n k)
  rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _),div_mul_div_comm,
    mul_left_comm (Real.sqrt _) (p k),←sq,Real.sq_sqrt hn.le,polarization,one_mul,
    div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact hk.contrast.trans_eq (by field_simp)

theorem fitted :
    ∃ g : ℕ → ℝ, Tendsto g atTop (𝓝 (Real.exp (-K^2/2))) ∧
      ∀ᶠ k in atTop, cross (ρ k) = p k*s k*g k := by
  let b := fun k => slope (n k) (s k)
  let g := fun k => if s k = 0 then b k else cross (ρ k)/(p k*s k)
  have hr' := hr.abs
  rw [abs_zero] at hr'
  refine ⟨g,close_limit (slope_limit h.size ht) hr' ?_,?_⟩
  · filter_upwards [h.finite,h.positive] with k hk hp
    have hn := size_pos (n k)
    have hi := hk.response
    rw [exact_slope] at hi
    by_cases hs : s k = 0
    · simp [g,hs,b]
    refine le_trans ?_ (le_abs_self _)
    rw [show g k = cross (ρ k)/(p k*s k) by simp [g,hs],div_sub' (mul_ne_zero hp.ne' hs),
      abs_div,abs_mul,abs_of_pos hp,div_le_iff₀ (by positivity)]
    exact hi.trans_eq (by field_simp)
  filter_upwards [h.finite,h.positive] with k hk hp
  by_cases hs : s k = 0
  · have hi := hk.response
    rw [exact_slope,hs,abs_zero,mul_zero,zero_mul,zero_mul,zero_div,sub_zero] at hi
    rw [hs,mul_zero,zero_mul]
    exact abs_nonpos_iff.mp hi
  simp only [g,ite_eq_right hs,mul_div_cancel₀ _ (mul_ne_zero hp.ne' hs)]

end Reading

end Squeezing.Polarization
