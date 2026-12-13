module

public import Squeezing.WeakAxisChain

@[expose] public section

/-!
# Transferring a positive form through a number weight
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} {g c h t a : ℝ} {v w : Space N}


variable {A B L J : Op N}

theorem eval_scaled (A : Op N) (z : ℝ) (v : Space N) :
    expval A ((z:ℂ) • v) = z^2 * expval A v := by
  simp only [expval,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.re_ofReal_mul]
  ring

theorem normalize_vector {v : Space N} (hv : v ≠ 0) :
    ∃ u : Space N, ‖u‖ = 1 ∧ v = (‖v‖:ℂ) • u := by
  have h := (norm_pos_iff.mpr hv)
  refine ⟨((‖v‖⁻¹:ℝ):ℂ) • v,?_,?_⟩
  · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
      inv_mul_cancel₀ h.ne']
  · rw [smul_smul,←Complex.ofReal_mul,mul_inv_cancel₀ h.ne',Complex.ofReal_one,one_smul]

def sym (A B : Op N) := A*B+B*A

theorem sym_star (ha : star A = A) (hb : star B = B) : star (sym A B) = sym A B := by
  rw [sym,star_add _ (B*A),star_mul A B,star_mul B A,ha,hb,add_comm]

theorem sym_eval (ha : star A = A) (hb : star B = B) (v : Space N) :
    expval (sym A B) v = 2 * (⟪A v,B v⟫_ℂ).re := by
  rw [sym,form_add,expval,expval,mul_apply_eq_comp,mul_apply_eq_comp,
      Radius.move ha v,Radius.move hb v]
  have h : (starRingEnd ℂ) ⟪A v,B v⟫_ℂ = ⟪B v,A v⟫_ℂ := inner_conj_symm _ _
  rw [←h,Complex.conj_re,two_mul]

/-- Test the anticommutator on an eigenbasis of B, even when the two
observables do not commute. -/
theorem recover (ha : ∀ v, ‖v‖ = 1 → 0 < expval A v)
    (hb : star B = B) (h : ∀ v, 0 ≤ expval (sym A B) v)
    (v : Space N) : 0 ≤ expval B v := by
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hb
  obtain ⟨b,E,he⟩ := HybridGibbs.eigenbasis B hs
  by_cases hv : v = 0
  · simp [hv,expval]
  obtain ⟨u,hu,hv'⟩ := normalize_vector hv
  obtain ⟨i,hi⟩ := HybridGibbs.trial_above_level B hs b E he u hu
  have hp : 0 < expval A (b i) := ha _ (b.norm_eq_one i)
  have hh := h (b i)
  rw [sym,form_add,expval,expval,mul_apply_eq_comp,mul_apply_eq_comp,Radius.move hb,
    he,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.re_ofReal_mul,←two_mul] at hh
  have he' : 0 ≤ E i :=
    nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_right hh (by norm_num)) hp
  conv_rhs => arg 2; rw [hv']
  rw [eval_scaled]
  exact mul_nonneg (sq_nonneg _) (he'.trans hi)

theorem sym_twice (A L : Op N) :
    sym A (sym A L) = (4:ℂ) • (A*L*A) + ad A (ad A L) := by
  simp only [sym,ad_eq,mul_add,add_mul,mul_sub,sub_mul,mul_assoc]
  module

theorem sandwich_eval (ha : star A = A) (L : Op N) (v : Space N) :
    expval (A*L*A) v = expval L (A v) := by
  rw [expval,mul_apply_eq_comp,mul_apply_eq_comp,Radius.move ha]
  rfl

/-- A double commutator bound compensates for the error of weighting L
by the anticommutator with A. -/
theorem weighted_positive (ha : star A = A) (hp : ∀ v, ‖v‖ = 1 → 0 < expval A v)
    (hl : star L = L) (hj : star J = J) (hn : ∀ v, 0 ≤ expval L v)
    (hd : ∀ v, -expval (ad A (ad A L)) v ≤ expval (sym A J) v)
    (v : Space N) : -expval J v ≤ expval (sym A L) v := by
  rw [neg_le_iff_add_nonneg',add_comm,←form_add]
  apply recover hp _ _ v
  · rw [star_add _ J,sym_star ha hl,hj]
  intro u
  have he : sym A (sym A L+J) = sym A (sym A L) + sym A J := by
    simp only [sym,mul_add,add_mul]
    abel
  rw [he,form_add,sym_twice,form_add,show (4:ℂ) = ((4:ℝ):ℂ) by norm_num,
      expval_rsmul,sandwich_eval ha]
  linarith only [hn (A u),hd u]

end Squeezing.WeakAxis
