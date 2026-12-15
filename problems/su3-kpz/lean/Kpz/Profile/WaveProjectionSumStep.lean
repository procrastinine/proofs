module

public import Kpz.Profile.WaveProjectionSumLieb
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# One projection and its commuting future sum

The exponential of a scaled projection is affine in the projection.
This gives the logarithmic comparison with the next input and
hence an upper bound for the next trace potential.
-/

@[expose] public section

noncomputable section

open Matrix NormedSpace
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.ProjectionSum

variable {n : ℕ}

variable {P M A : Operator n} {K : ℝ}

lemma hermitian_scale (h : A.IsHermitian) (t : ℝ) : (t • A).IsHermitian :=
  h.smul (IsSelfAdjoint.all _)

lemma projection_exp (hp : IsStarProjection P) (t : ℝ) :
    exp (t • P) = 1 + (Real.exp t - 1) • P := by
  have h : P.IsHermitian := hp.isSelfAdjoint
  have hs := (isIdempotentElem_iff_spectrum_subset ℝ P h.isSelfAdjoint).mp hp.isIdempotentElem
  rw [← CFC.real_exp_eq_normedSpace_exp (hermitian_scale h t).isSelfAdjoint,
    ← cfc_smul_id (R:=ℝ) t P h.isSelfAdjoint,
    ← cfc_comp Real.exp (fun x : ℝ => t • x) P h.isSelfAdjoint]
  have he : Set.EqOn (Real.exp ∘ (fun x : ℝ => t • x))
      (fun x => 1 + (Real.exp t - 1) • x) (spectrum ℝ P) := by
    intro z hz
    rcases hs hz with h₀|h₁
    · simp [h₀]
    · have h₁' : z=1 := h₁
      simp [h₁']
  rw [cfc_congr he,cfc_add P (fun _ => 1) (fun x => (Real.exp t - 1) • x),
    cfc_const _ P h.isSelfAdjoint,map_one,cfc_smul_id _ P h.isSelfAdjoint]

lemma increment_bound (hk : 0 ≤ K) :
    (Real.exp (1/(K+2))-1)*(K+1) ≤ 1 := by
  have hp : 0 < K+2 := by positivity
  have he := Real.add_one_le_exp (-(1/(K+2)))
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at he
  have hh := mul_le_mul_of_nonneg_right he hp.le
  field_simp at hh
  linarith only [hh]

theorem projection_log (hk : 0 ≤ K) (hp : IsStarProjection P) (h₀ : 1 ≤ M)
    (hm : M ≤ (K+1) • (1 : Operator n)) (hc : Commute P M) :
    (1/(K+2)) • P + CFC.log M ≤ CFC.log (M+P) := by
  let +nondep : NormedAlgebra ℚ (Operator n) := .restrictScalars ℚ ℂ _
  let u := 1/(K+2)
  have hpm : Commute (u • P) (CFC.log M) :=
    (hc.symm.cfc_real Real.log).symm.smul_left u
  have hP : P.IsHermitian := hp.isSelfAdjoint
  have h := tilted_hermitian (hermitian_scale hP u) M
  rw [← CFC.log_exp _ h.isSelfAdjoint]
  apply CFC.log_le_log _ (exp_positive h).isStrictlyPositive
  rw [exp_add_of_commute hpm,CFC.exp_log M (positive_of_one_le h₀).isStrictlyPositive,
    projection_exp hp,add_mul,one_mul,smul_mul_assoc]
  have h' : Commute P ((K+1) • (1 : Operator n)-M) :=
    ((Commute.one_right P).smul_right _).sub_right hc
  have h'' := h'.mul_nonneg hp.nonneg (sub_nonneg.mpr hm)
  rw [mul_sub,mul_smul_comm,mul_one,sub_nonneg] at h''
  have hu : 0 ≤ Real.exp u - 1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by unfold u; positivity))
  apply add_le_add_right
  refine (smul_le_smul_of_nonneg_left h'' hu).trans ?_
  rw [smul_smul]
  exact (smul_le_smul_of_nonneg_right (increment_bound hk) hp.nonneg).trans_eq (one_smul _ _)

theorem potential_step (hk : 0 ≤ K) (ha : A.IsHermitian) (hp : IsStarProjection P)
    (h₀ : 1 ≤ M) (hm : M ≤ (K+1) • (1 : Operator n)) (hc : Commute P M) :
    potential (A + (1/(K+2)) • P) M ≤ potential A (M+P) := by
  unfold potential
  rw [add_assoc]
  have hP : P.IsHermitian := hp.isSelfAdjoint
  exact traceExp_mono (ha.add (tilted_hermitian (hermitian_scale hP _) M))
    (add_le_add_right (projection_log hk hp h₀ hm hc) A)

end Kpz.Profile.UniformColour.Certificate.Square.ProjectionSum
