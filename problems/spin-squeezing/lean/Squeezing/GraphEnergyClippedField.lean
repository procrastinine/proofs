module

public import Squeezing.GraphEnergyClippedModes

@[expose] public section

/-!
# Fourier multipliers as bond tests

The real part of a filtered difference is enough for the swap identity.
This permits arbitrary real multipliers without a symmetry restriction.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset
open scoped ComplexConjugate

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]


def field (e : Γ) (h : Mode Γ → ℝ) (z : Γ → ℝ) (i : Γ) :=
  (synthesize (fun k => (h k:ℂ) * transform (diff e z) k) i).re

def bias (e : Γ) (h : Mode Γ → ℝ) := (∑ k, step e k * h k)/volume Γ

def test (e : Γ) (h : Mode Γ → ℝ) (z : Γ → ℝ) (i : Γ) :=
  -diff e z i * field e h z i + bias e h * (diff e z i)^2

theorem field_pair (e : Γ) (h : Mode Γ → ℝ) (z : Γ → ℝ) :
    ∑ i, diff e z i * field e h z i = 2*∑ k, step e k * h k * intensity z k := by
  let v := diff e z
  have hf (k : Mode Γ) : conj (transform v k) * ((h k:ℂ) * transform v k) =
      ↑(h k * ‖transform v k‖^2) := by
    rw [Complex.ofReal_mul,Complex.sq_norm,←Complex.mul_conj]
    ring
  have he := transform_pair v (fun k => (h k:ℂ)*transform v k)
  simp only [hf,←Complex.ofReal_sum,←Complex.ofReal_div] at he
  have hh := congrArg Complex.re he
  simp only [Complex.re_sum,Complex.re_ofReal_mul,Complex.ofReal_re] at hh
  rw [show (∑ i, diff e z i * field e h z i) = _ from hh]
  rw [sum_div,Finset.mul_sum]
  exact sum_congr rfl fun k _ => by
    rw [mul_div_assoc,show ‖transform v k‖^2 / volume Γ = intensity (diff e z) k by rfl,
      difference_intensity]
    ring

theorem field_square (e : Γ) (h : Mode Γ → ℝ) (z : Γ → ℝ) :
    ∑ i, (field e h z i)^2 ≤ 2*∑ k, step e k * (h k)^2 * intensity z k := by
  let u := fun k => (h k:ℂ) * transform (diff e z) k
  refine (sum_le_sum (s:=univ) fun i _ =>
    show (field e h z i)^2 ≤ ‖synthesize u i‖^2 from ?_).trans_eq ?_
  · rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  rw [synthesis_energy,sum_div,Finset.mul_sum]
  exact sum_congr rfl fun k _ => by
    dsimp only [u]
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_div_assoc,
      show ‖transform (diff e z) k‖^2 / volume Γ = intensity (diff e z) k by rfl,
      difference_intensity]
    ring

theorem bias_sq {e : Γ} (he : e ≠ 0) (h : Mode Γ → ℝ) :
    volume Γ * (bias e h)^2 ≤ ∑ k, step e k * (h k)^2 := by
  have hv := vol_pos Γ
  have hh := weighted_square (step_nonneg e) h
  rw [sum_step he] at hh
  rw [bias,div_pow,←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh hv.le]

theorem test_square {e : Γ} (he : e ≠ 0) (h : Mode Γ → ℝ) {z : Γ → ℝ}
    (hz : ∀ i, |diff e z i| ≤ 1) :
    ∑ i, (test e h z i)^2 ≤ ∑ k, step e k * (h k)^2 * (4*intensity z k+2) := by
  have hh (i : Γ) : (test e h z i)^2 ≤ 2*(field e h z i)^2 + 2*(bias e h)^2 := by
    have hd : (diff e z i)^2 ≤ 1 := by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hz i) 2
    have ht := pow_le_pow_left₀ (sq_nonneg _) hd 2
    unfold test
    linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg (field e h z i)),
      mul_le_mul_of_nonneg_right ht (sq_nonneg (bias e h)),
      sq_nonneg (diff e z i * field e h z i + bias e h * (diff e z i)^2)]
  refine (sum_le_sum fun i _ => hh i).trans ?_
  simp only [sum_add_distrib,←Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul,
    ←show volume Γ = (Fintype.card Γ:ℝ) by rfl]
  have ha := field_square e h z
  have hb := bias_sq he h
  simp only [mul_add,←mul_assoc,mul_right_comm _ (4:ℝ),sum_add_distrib,
    ←Finset.sum_mul] at *
  linarith only [ha,hb]



theorem test_sum (e : Γ) (h : Mode Γ → ℝ) (z : Γ → ℝ) :
    ∑ i, test e h z i = 2*(bias e h * (∑ k, step e k * intensity z k) -
      ∑ k, step e k * h k * intensity z k) := by
  simp only [test,neg_mul,sum_add_distrib,sum_neg_distrib,←Finset.mul_sum,
    mean_difference,field_pair]
  ring

end Squeezing.GraphEnergy.Clipped
