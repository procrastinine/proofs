module

public import Mbl.Heisenberg.Overlap

/-!
# From one insulating interval to centered local observables
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.LateTime Thermal
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {Λ : Finset ℤ} {W R ε s : ℝ} {ω : ℤ → ℝ} {x : ℤ}

/-- Centering changes a correction by a multiple of the identity. -/
def subtractMean (A : Op Λ) : Op Λ :=
  A - (normalizedTrace A : ℂ) • (1 : Op Λ)

lemma subtractMean_mean (A : Op Λ) : normalizedTrace (subtractMean A) = 0 := by
  have he : (Fintype.card (Config Λ) : ℝ) ≠ 0 := by positivity
  simp only [subtractMean,normalizedTrace,trace_sub,trace_smul,trace_one,smul_eq_mul,
    Complex.sub_re,Complex.mul_re,Complex.natCast_im,Complex.natCast_re,Complex.ofReal_re,
    mul_zero,sub_zero,div_mul_cancel₀ _ he,sub_self,zero_div]

lemma subtractMean_bound (A : Op Λ) : ‖subtractMean A‖ ≤ 2 * ‖A‖ := by
  refine (norm_sub_le A _).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,norm_one,mul_one,two_mul]
  exact add_le_add le_rfl (abs_trace_le _)

lemma subtractMean_adjoint {A : Op Λ} (ha : IsSelfAdjoint A) :
    IsSelfAdjoint (subtractMean A) := by
  rw [isSelfAdjoint_iff,subtractMean,star_sub,ha.star_eq,star_smul,star_one]
  simp

/-- The current integrated for time t with the charge kept fixed. -/
def linearChange (G A : Op Λ) (t : ℝ) :=
  (t : ℂ) • (Complex.I • (G*A-A*G))

lemma linearChange_adjoint {G A : Op Λ} (hg : IsSelfAdjoint G)
    (ha : IsSelfAdjoint A) (t : ℝ) :
    IsSelfAdjoint (linearChange G A t) := by
  rw [isSelfAdjoint_iff,linearChange,star_smul,star_smul,star_sub,star_mul,star_mul,
    ha.star_eq,hg.star_eq]
  rw [Complex.star_def,Complex.conj_ofReal,Complex.conj_I,
    neg_smul,← smul_neg,neg_sub]

lemma linearChange_mean (G A : Op Λ) (t : ℝ) :
    normalizedTrace (linearChange G A t) = 0 := by
  rw [normalizedTrace,linearChange,trace_smul,trace_smul,trace_sub,trace_mul_comm,sub_self]
  simp

theorem NearCut.local_terms (h : NearCut Λ W ω x R ε) (t : ℝ) (hε : 0 ≤ ε)
    (hs : 2*R + 1 + |t| * ε ≤ s) :
    ∃ A : Op Λ, LocalTerm x s A ∧
      LocalTerm x s (linearChange (H Λ W ω) (left Λ x + A) t) := by
  obtain ⟨y,l,hxy,hr,D,hD,hd,hb,hc⟩ := h
  let F := left Λ y - left Λ x + D
  have hx : (x:ℝ) ≤ y := by exact_mod_cast hxy
  have hl := Nat.cast_nonneg (α := ℝ) l
  have hp := mul_nonneg (abs_nonneg t) hε
  have hF : IsSelfAdjoint F := ((left_selfAdjoint Λ y).sub (left_selfAdjoint Λ x)).add hD
  have hn : ‖F‖ ≤ R := (norm_add_le _ _).trans ((add_le_add (left_sub_norm hxy Λ) hb).trans
    (by linarith))
  have hf : Supported (Finset.Icc x (y+l+1)) F := by
    apply Supported.add
    · exact (left_sub_supported Λ hxy).mono (by
        intro i hi; simp only [mem_Ioc,mem_Icc] at hi ⊢; omega)
    · exact hd.mono (by intro i hi; simp only [mem_Ioc,mem_Icc] at hi ⊢; omega)
  have hR : ((y+l+1 : ℤ) : ℝ) - x ≤ s := by push_cast; linarith
  refine ⟨subtractMean F, ⟨subtractMean_adjoint hF,subtractMean_mean _,
    (subtractMean_bound _).trans (by linarith),y+l+1,hR,
    hf.sub ((Supported.one _).smul _)⟩, ?_⟩
  have he (G : Op Λ) : G * (left Λ x + subtractMean F) - (left Λ x + subtractMean F) * G =
      G * (left Λ y + D) - (left Λ y + D) * G := by
    simp only [subtractMean, F, mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc,
      one_mul,mul_one]
    abel
  refine ⟨linearChange_adjoint (H_selfAdjoint _ _ _)
    ((left_selfAdjoint Λ x).add (subtractMean_adjoint hF)) t,linearChange_mean _ _ _,?_,
    y+l+1,hR,?_⟩
  · rw [linearChange,he,norm_smul,norm_smul,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs]
    have hi : ε * Real.exp (-(l:ℝ)) ≤ ε :=
      mul_le_of_le_one_right hε (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl))
    exact (mul_le_mul_of_nonneg_left (hc.trans hi) (abs_nonneg t)).trans (by linarith)
  · rw [linearChange,he]
    exact (((corrected_support hd W ω).mono
      (Finset.Icc_subset_Icc hxy le_rfl)).smul _).smul _

end Mbl.Heisenberg
