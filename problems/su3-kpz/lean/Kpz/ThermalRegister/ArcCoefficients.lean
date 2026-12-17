import Kpz.ThermalRegister.GateArc
import Kpz.ThermalRegister.LadderCubic
import Kpz.ThermalRegister.NearBracket

/-!
# Local spin coefficients on the reciprocal rapidity path

The bounds are uniform from the identity to t = 1. The same estimates
apply to the auxiliary Casimir because it is a sum of squares of
the fundamental coefficients.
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
variable {t : ℝ}

def letterCost (V : Rep G (Fin d)) (h : ℝ) :=
  ‖V.T‖ / V.cT * size h + (rate V h + (size h * rate V h + rate V h))

def reductionCost (V : Rep G (Fin d)) (h : ℝ) :=
  (1/2:ℝ) * (N * (2*letterCost V h*letterCost V h)) + ‖shiftCas h‖

lemma letterCost_nonneg (hv : 0 < V.cT) (hh : 0 < h) : 0 ≤ letterCost V h := by
  have he := size_pos hh
  have hr := rate_nonneg V h
  unfold letterCost
  positivity

lemma reductionCost_nonneg (hv : 0 < V.cT) (hh : 0 < h) : 0 ≤ reductionCost V h := by
  have he := letterCost_nonneg hv hh
  unfold reductionCost
  positivity

variable [Nonempty α] [NeZero d]

lemma arc_comm (hs : 1 ≤ s) (ht : |t| ≤ 1) (i : Bool) (a : Fin N) :
    ‖adM (P.arc t) (auxHom α (Fin d) (P.letter i a))‖ ≤
    (s:ℝ)⁻¹ * (rate V h + (size h * rate V h + rate V h)) := by
  let Z := auxHom α (Fin d) (P.letter i a)
  have h₁ := P.first_scaled hs false i a
  have h₂ := P.first_scaled hs true i a
  have hc := size_pos P.pos
  have hb := rate_nonneg V h
  have h₃ := (P.norm_ad_even hs Z).trans (mul_le_mul_of_nonneg_left h₁ hc.le)
  have he : adM Z 1 = 0 := by simp [ad_apply]
  rw [ad_skew,norm_neg,arc,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (arcScale_pos ..)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (arcScale_le ..)).trans ?_
  change ‖adM Z (P.arcPolynomial t)‖ ≤ _
  rw [arcPolynomial,map_add,map_add,he,zero_add,map_smul,map_smul]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    arcLinear,map_smul,norm_smul,Complex.norm_I,one_mul,
    arcQuadratic,map_sub,map_smul]
  have h₄ := (norm_sub_le (adM Z P.even) (Complex.I • adM Z (P.scaled true)))
  rw [norm_smul,Complex.norm_I,one_mul] at h₄
  refine (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) ht).trans h₁)
    ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)).trans
      (h₄.trans (add_le_add h₃ h₂)))).trans_eq (by ring)

lemma arc_coefficient (hv : 0 < V.cT) (hs : 1 ≤ s) (ht : |t| ≤ 1) (i : Bool) (a : Fin N) :
    Coefficient (P.arc t) (s:ℝ)⁻¹ (letterCost V h) (P.letter i a) := by
  have hc := size_pos P.pos
  have hb := rate_nonneg V h
  refine ⟨by positivity,(P.norm_letter hv hs i a).trans ?_,(P.arc_comm hs ht i a).trans ?_⟩
  · exact le_add_of_nonneg_right (by positivity)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

lemma arc_casimir (hv : 0 < V.cT) (hs : 1 ≤ s) (ht : |t| ≤ 1) :
    Coefficient (P.arc t) (s:ℝ)⁻¹ (reductionCost V h) P.reducedCasimir := by
  rw [P.reducedCasimir_eq]
  have hl := P.arc_coefficient hv hs ht false
  have h₁ := Coefficient.sum (S:=univ) (by positivity : 0 ≤ (s:ℝ)⁻¹)
    (fun a _ => (hl a).mul (hl a))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₁
  have h₂ := (Coefficient.one (P.arc t) (by positivity : 0 ≤ (s:ℝ)⁻¹)).smul
    (((s:ℂ)^2)⁻¹ * shiftCas h)
  refine ((h₁.smul (1/2)).add h₂).mono ?_
  rw [reductionCost,show ‖(1/2:ℂ)‖ = 1/2 by norm_num,norm_mul,norm_inv,norm_pow,
    Complex.norm_natCast,mul_one]
  exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hs))))

lemma near_scaled (hv : 0 < V.cT) (hs : 1 ≤ s) (ht : |t| ≤ 1) (j : Bool) :
    NearSpin V (P.arc t) (s:ℝ)⁻¹ (letterCost V h + h/2) (P.scaled j) := by
  have hh := P.pos
  have hl := letterCost_nonneg hv hh
  have hw := NearSpin.linear V (by positivity : 0 ≤ (s:ℝ)⁻¹) hl
    (P.arc_coefficient hv hs ht j)
  cases j
  · rw [Kpz.ThermalRegister.Response.scaled_first]
    refine hw.add (.error V _ (by positivity) (by positivity) ?_)
    rw [norm_smul,norm_one,mul_one,norm_mul,norm_inv,Complex.norm_natCast,norm_div,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,show ‖(2:ℂ)‖ = 2 by norm_num]
  rw [Kpz.ThermalRegister.Response.scaled_second]
  exact hw.mono (le_add_of_nonneg_right (by positivity))

end Kpz.ThermalCurrent.Quadratic

