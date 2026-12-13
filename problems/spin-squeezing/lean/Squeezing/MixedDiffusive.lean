module

public import Squeezing.MixedDiffusiveFinite
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-!
# A uniform determinant estimate before loss of contrast

The leading asymptotic is valid throughout the region $s=o(\sqrt N)$.
In particular it remains a relative estimate when the shear is much
larger than the cube-root scale and the determinant diverges.
-/

noncomputable section
namespace Squeezing.Mixed.Diffusive

open Filter OAT CubicTime
open scoped Topology

variable {n : ℕ → ℕ} {s : ℕ → ℝ}

def cubic (n : ℕ) (p s : ℝ) := p^2*s^6/(6*particles n^2)

def correction (n : ℕ) (p s : ℝ) :=
  let t := (s/Real.sqrt (particles n)*Real.sinc (s/particles n))^2
  p^2*fraction 1 n*(-t+2*fraction 0 n*t^2)

def factor (n : ℕ) (s : ℝ) :=
  fraction 1 n*fraction 0 n*fraction (-1) n*fraction (-11) n*Real.sinc (s/particles n)^6

def remainder (n : ℕ) (s : ℝ) :=
  54*(s/Real.sqrt (particles n))^2*Real.sinc (s/particles n)^8

theorem cubic_nonneg (n : ℕ) (p s : ℝ) : 0 ≤ cubic n p s := by unfold cubic; positivity

theorem leading_split (n : ℕ) (p s : ℝ) :
    p^2*leading n (Real.sin (s/particles n)^2) =
      correction n p s + cubic n p s * factor n s := by
  have hp := size_pos n
  simp only [correction,cubic,factor,leading,fraction,scale_cube,sine,
    mul_pow (s/Real.sqrt (particles n)),div_pow s (Real.sqrt _),Real.sq_sqrt hp.le]
  field_simp
  ring

theorem remainder_eq (n : ℕ) (p s : ℝ) :
    9*p^2*particles n^5*Real.sin (s/particles n)^8 = cubic n p s * remainder n s := by
  have hp := size_pos n
  rw [cubic,remainder,sine,div_pow s (Real.sqrt _),Real.sq_sqrt hp.le]
  field_simp
  ring

theorem relative {D x y w z : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z)
    (hd : |D-(1+(x+w*y))| ≤ w*z) :
    |D/(1+w)-1| ≤ |x| + |y-1| + z := by
  have hp : 0 < 1+w := by positivity
  rw [div_sub_one hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  rw [abs_le] at hd ⊢
  constructor
  · linear_combination hd.1 + neg_le_abs x + w*neg_le_abs (y-1) + w*abs_nonneg x +
      abs_nonneg (y-1) + hz
  · linear_combination hd.2 + le_abs_self x + w*le_abs_self (y-1) + w*abs_nonneg x +
      abs_nonneg (y-1) + hz

theorem relative_bound (n : ℕ) (p s : ℝ) (hs : 2*Real.sin (s/particles n)^2 ≤ 1) :
    |determinant n p (s/particles n)/(1+cubic n p s)-1| ≤
      |correction n p s| + |factor n s-1| + remainder n s := by
  have h := determinant_bound n p (s/particles n) hs
  rw [leading_split,remainder_eq] at h
  exact relative (cubic_nonneg _ _ _) (by unfold remainder; positivity) h

theorem early_determinant (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun k => s k / Real.sqrt (particles (n k))) atTop (𝓝 0)) (p : ℝ) :
    Tendsto (fun k => determinant (n k) p (s k/particles (n k)) /
      (1+p^2*s k^6/(6*particles (n k)^2))) atTop (𝓝 1) := by
  have hs := sinc_limit hn ht 1
  simp only [one_mul] at hs
  have hsmall := ((Real.continuous_sin.continuousAt.tendsto.comp (phase hn ht)).pow 2).const_mul 2
  simp only [Real.sin_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at hsmall
  have hf (x : ℝ) : Tendsto (fun k => fraction x (n k)) atTop (𝓝 1) :=
    (fraction_limit x).comp hn
  have h₁ : Tendsto (fun k => correction (n k) p (s k)) atTop (𝓝 0) := by
    have hh := (ht.mul hs).pow 2
    simpa [correction] using!
      ((hf 1).const_mul (p^2)).mul (hh.neg.add (((hf 0).const_mul 2).mul (hh.pow 2)))
  have h₂ : Tendsto (fun k => factor (n k) (s k)) atTop (𝓝 1) := by
    simpa [factor] using! ((((hf 1).mul (hf 0)).mul (hf (-1))).mul (hf (-11))).mul (hs.pow 6)
  have h₃ : Tendsto (fun k => remainder (n k) (s k)) atTop (𝓝 0) := by
    simpa [remainder] using! ((ht.pow 2).const_mul 54).mul (hs.pow 8)
  have he := (h₁.abs.add (h₂.sub_const 1).abs).add h₃
  simp only [sub_self,abs_zero,zero_add] at he
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ he
  filter_upwards [hsmall.eventually (eventually_lt_nhds zero_lt_one)] with k hk
  exact relative_bound (n k) p (s k) hk.le

theorem early (hn : Tendsto n atTop atTop) (hs : ∀ᶠ k in atTop, s k ≠ 0)
    (ht : Tendsto (fun k => s k / Real.sqrt (particles (n k))) atTop (𝓝 0)) (p : ℝ) :
    Tendsto (fun k => polarization (n k) p (s k/particles (n k))) atTop (𝓝 p) ∧
    Tendsto (fun k => shear (n k) p (s k/particles (n k)) / s k) atTop (𝓝 p) ∧
    Tendsto (fun k => determinant (n k) p (s k/particles (n k)) /
      (1+p^2*s k^6/(6*particles (n k)^2))) atTop (𝓝 1) :=
  ⟨by simpa using! polarization_limit hn ht p,by simpa using! shear_limit hn hs ht p,
    early_determinant hn ht p⟩

theorem finite_positive {p K : ℝ} (hp : p ≠ 0) (hk : K ≠ 0) :
    0 < p^2*(1-Real.exp (-2*K^2))/2 - (p*Real.exp (-K^2/2)*K)^2 := by
  have h : 0 < Real.sinh (K^2)-K^2 :=
    sub_pos.mpr (Real.self_lt_sinh_iff.mpr (sq_pos_of_ne_zero hk))
  apply (mul_pos (mul_pos (sq_pos_of_ne_zero hp) (Real.exp_pos (-K^2))) h).trans_eq
  rw [Real.sinh_eq,mul_sub,mul_div_assoc',mul_sub,mul_assoc (p^2),
    ←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_assoc (p^2),←Real.exp_add,
    show -K^2 + -K^2 = -2*K^2 by ring,mul_pow,mul_pow,
    pow_two (Real.exp _),←Real.exp_add,show -K^2/2 + -K^2/2 = -K^2 by ring]
  ring

end Squeezing.Mixed.Diffusive
