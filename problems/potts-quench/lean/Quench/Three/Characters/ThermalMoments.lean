module

public import Quench.Three.Characters.WeightedWindows
public import Quench.Three.Characters.Series
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# All moments of the scaled energy and momentum

A power times a Boltzmann factor is dominated by a slower exponential
decay in the entire finite-size momentum cone. One estimate works
for the ring and for every family of the limiting spectrum.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Modular

open Spectral
open scoped Classical Real

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {n : ℕ}
    {S : ∀ i, RowSpectrum Colour (N i)}

variable {A B u y r p : ℝ}

def cone (r p : ℝ) : Prop := -1 ≤ r ∧ |p| ≤ 2*(r+2)

theorem line_cone (hn : 0 < n) (L : RowLine Colour (finRotate n)) :
    cone (n*L.rate normalization) (n*L.momentum) := by
  let Ω := ringVacuum Colour n
  have hv := (ground_interval Ω normalization hn).1
  have hh := mul_nonneg (Nat.cast_nonneg n) (L.gap_nonneg Ω ell_pos.le ell_upper)
  have he := L.gap_eq Ω normalization
  have hs := L.momentum_bound Ω hn ell_three ell_pos.le ell_upper
  rw [show q Colour = 3 by norm_num [q,Colour]] at hs
  refine ⟨by rw [he] at hh;linarith,hs.trans ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_right (show π/2 ≤ 2 by linarith [Real.pi_lt_four])
    (show 0 ≤ n * L.gap Ω ell + (3-1)/2 by linarith)) ?_
  rw [he]
  linarith

theorem Label.cone (a : Label) : cone a.rate a.momentum := by
  have h := a.momentum_bound
  have hr : -1 ≤ a.rate := by linarith [abs_nonneg a.momentum]
  exact ⟨hr, by linarith⟩

def modeMoment (k m : ℕ) (u y r p : ℝ) : ℂ :=
  (Complex.I * (p:ℂ))^k * (-(r:ℂ))^m *
    Complex.exp (-(y:ℂ)*r + Complex.I * u * p)

def momentCost (d : ℕ) (A B : ℝ) : ℝ :=
  (4/A)^d * ↑d.factorial * Real.exp (A+B)

theorem momentCost_pos (d : ℕ) (hA : 0 < A) (B : ℝ) :
    0 < momentCost d A B := by unfold momentCost;positivity

theorem moment_norm (k m : ℕ) (u y r p : ℝ) :
    ‖modeMoment k m u y r p‖ = |p|^k * |r|^m * Real.exp (-y*r) := by
  simp [modeMoment,norm_pow,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem moment_dominated (k m : ℕ) (u : ℝ) (hA : 0 < A)
    (hy : y ∈ Set.Icc A B) (h : cone r p) :
    ‖modeMoment k m u y r p‖ ≤ momentCost (k+m) A B * Real.exp (-(A/2)*r) := by
  let D := 2*(r+2)
  have hd : 0 < D := by unfold D;linarith [h.1]
  have hr : |r| ≤ D := by unfold D;rw [abs_le];constructor <;> linarith [h.1]
  have hp : |p| ≤ D := h.2
  have he : D^(k+m) ≤ (4/A)^(k+m) * ↑(k+m).factorial * Real.exp (A/4*D) := by
    have hh := Real.pow_div_factorial_le_exp (A/4*D) (by positivity) (k+m)
    rw [div_le_iff₀ (by positivity)] at hh
    have hx := mul_le_mul_of_nonneg_left hh (show 0 ≤ (4/A)^(k+m) by positivity)
    rw [← mul_pow,show 4/A*(A/4*D) = D by field_simp] at hx
    exact hx.trans_eq (by ring)
  rw [moment_norm]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hp k) (pow_le_pow_left₀ (abs_nonneg _) hr m)
      (by positivity) (by positivity)) (Real.exp_pos _).le).trans ?_
  rw [← pow_add]
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
  rw [momentCost,mul_assoc,mul_assoc ((4/A)^(k+m) * _),← Real.exp_add,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  unfold D
  nlinarith [h.1,hy.1,hy.2]


theorem moment_angular (k m : ℕ) (u y r p : ℝ) :
    HasDerivAt (fun v => modeMoment k m v y r p) (modeMoment (k+1) m u y r p) u := by
  have h := (((((hasDerivAt_id' u).ofReal_comp.const_mul Complex.I).mul_const
    (p:ℂ)).const_add (-(y:ℂ)*r)).cexp).const_mul ((Complex.I * (p:ℂ))^k * (-(r:ℂ))^m)
  refine h.congr_deriv ?_
  simp only [modeMoment,Complex.ofReal_one,pow_succ]
  ring

theorem moment_vertical (k m : ℕ) (u y r p : ℝ) :
    HasDerivAt (fun v => modeMoment k m u v r p) (modeMoment k (m+1) u y r p) y := by
  have h := (((((hasDerivAt_id' y).ofReal_comp.neg).mul_const
    (r:ℂ)).add_const (Complex.I * u * p)).cexp).const_mul ((Complex.I * (p:ℂ))^k * (-(r:ℂ))^m)
  refine h.congr_deriv ?_
  simp only [modeMoment,Pi.neg_apply,Complex.ofReal_one,pow_succ]
  ring

theorem moment_continuous (k m : ℕ) :
    Continuous (fun a : (ℝ × ℝ) × (ℝ × ℝ) =>
      modeMoment k m a.1.1 a.1.2 a.2.1 a.2.2) := by
  unfold modeMoment
  fun_prop
end Quench.Potts.Three.Modular
end
