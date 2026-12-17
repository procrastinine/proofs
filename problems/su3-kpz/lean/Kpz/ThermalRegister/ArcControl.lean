import Kpz.ThermalRegister.ArcCoefficients
import Kpz.ThermalRegister.GateVelocity

/-!
# The reciprocal path is approximately a spin rotation

The bracket of the normalized couplings is a spin generator up to
one auxiliary commutator. The cubic term also has this form by the
three-mode relation. This controls the full path with the same
constant for every register size.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent.Quadratic

open Sparse

variable {α τ : Type} [Fintype α] [DecidableEq α] [Fintype τ] [DecidableEq τ]
    {N d s n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}
    (P : Quadratic V α s h)

def bracketCost (V : Rep G (Fin d)) (h : ℝ) :=
  N * (N * (‖G.f‖*(2*letterCost V h*letterCost V h) +
    (‖V.T‖ / V.cT * rate V h)*‖V.T‖^2))

def cubeError (V : Rep G (Fin d)) (h : ℝ) :=
  ‖(1+h/6:ℂ)‖*(size h * size h) + ‖(h/6:ℂ)‖*(size h + reductionCost V h)

def cubeCost (V : Rep G (Fin d)) (h : ℝ) :=
  2*reductionCost V h*(letterCost V h+h/2) + cubeError V h

def velocityCost (V : Rep G (Fin d)) (h : ℝ) :=
  bracketCost V h + ((1 + size h)*(letterCost V h+h/2) +
    2*(letterCost V h+h/2) + cubeCost V h)

variable [Nonempty α] [NeZero d] {t : ℝ}

lemma near_bracket (hv : 0 < V.cT) (hs : 1 ≤ s) (ht : |t| ≤ 1) :
    NearSpin V (P.arc t) (s:ℝ)⁻¹ (bracketCost V h)
      (adM (P.scaled false) (P.scaled true)) := by
  have he := NearSpin.bracket V (P.arc_coefficient hv hs ht false)
    (P.arc_coefficient hv hs ht true) (by positivity)
    (mul_nonneg (by positivity : 0 ≤ ‖V.T‖ / V.cT) (rate_nonneg V h))
    (fun b c => by rw [← div_eq_inv_mul]; exact P.norm_comm hv hs false true b c)
  rw [Kpz.ThermalRegister.Response.scaled_first,Kpz.ThermalRegister.Response.scaled_second]
  simpa only [ad_apply,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,add_sub_add_right_eq_sub] using! he

lemma near_cube (hv : 0 < V.cT) (hc : P.Cubic) (hs : 1 ≤ s) (ht : |t| ≤ 1) :
    NearSpin V (P.arc t) (s:ℝ)⁻¹ (cubeCost V h)
      (P.scaled false * (P.scaled false * P.scaled false)) := by
  have hd := P.arc_casimir hv hs ht
  have hl := size_pos P.pos
  have hh := hd.nonneg
  rw [P.scaled_cube hc]
  refine ((P.near_scaled hv hs ht false).aux hd).add
    (.error V _ (by positivity) (by unfold cubeError; positivity) ?_)
  have hw := P.norm_scaled hs false
  have hs' : (s:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hs)
  rw [norm_smul,norm_inv,Complex.norm_natCast,cubeError]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((norm_mul_le ..).trans
      (mul_le_mul hw hw (norm_nonneg _) hl.le)) (norm_nonneg _)
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_add_le ..).trans (add_le_add ?_ ((norm_register _).trans hd.bound))
  rw [norm_smul,norm_inv,Complex.norm_natCast]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs').trans hw

theorem near_velocity (hv : 0 < V.cT) (hc : P.Cubic) (hs : 1 ≤ s) (ht : |t| ≤ 1) :
    NearSpin V (P.arc t) (s:ℝ)⁻¹ (velocityCost V h) (P.velocity t) := by
  have ha := P.near_scaled hv hs ht false
  have hb := P.near_scaled hv hs ht true
  have hh := P.near_cube hv hc hs ht
  have he := P.near_bracket hv hs ht
  have ht₂ := pow_le_one₀ (abs_nonneg _) ht (n:=2)
  have h₁ : ‖1 - (t:ℂ)^2 * shiftRatio s h‖ ≤ 1 + size h := by
    refine (norm_sub_le ..).trans ?_
    rw [norm_one,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg (shiftRatio_nonneg ..)]
    exact add_le_add le_rfl ((mul_le_of_le_one_left (shiftRatio_nonneg ..) ht₂).trans
      (shiftRatio_le hs P.pos))
  have h₂ : ‖(2*t:ℂ)‖ ≤ 2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,show ‖(2:ℂ)‖=2 by norm_num]
    linarith
  have h₃ : ‖(t:ℂ)^2/2‖ ≤ 1 := by
    rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,show ‖(2:ℂ)‖=2 by norm_num]
    linarith
  have h₄ : ‖-(t:ℂ)^2/2‖ ≤ 1 := by rwa [neg_div,norm_neg]
  have hx := ((he.smul (-(t:ℂ)^2/2)).mono
    (mul_le_of_le_one_left he.nonneg h₄)).add
    (((((ha.smul _).mono (mul_le_mul_of_nonneg_right h₁ ha.nonneg)).sub
      ((hb.smul _).mono (mul_le_mul_of_nonneg_right h₂ hb.nonneg))).add
      ((hh.smul _).mono (mul_le_of_le_one_left hh.nonneg h₃))).smul Complex.I)
  rw [Complex.norm_I,one_mul] at hx
  exact (hx.smul ((arcScale s h t:ℂ)^2)).mono (mul_le_of_le_one_left hx.nonneg
    (by rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (arcScale_pos ..)]
        exact pow_le_one₀ (arcScale_pos ..).le (arcScale_le ..)))

end Kpz.ThermalCurrent.Quadratic

