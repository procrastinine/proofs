module

public import Mbl.Heisenberg.Thermal.Marked

/-!
# Gibbs clustering at every finite inverse temperature

Combining the imaginary-time localization and the dependence on a positive
test gives a correlation bound for bounded positive observables. Decomposing
a general observable into positive tests then gives the same decay for its
connected correlation with the spin at zero.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {Λ S : Finset ℤ} {A P X U : Op Λ} {W β B M D : ℝ} {ω : ℤ → ℝ}

private lemma probe_rescale (hM : 0 < M) (P U A : Op Λ)
    (h : |probe P (M⁻¹ • U) A - probe P (M⁻¹ • U) 1| ≤ D) :
    |probe P U A - probe P U 1| ≤ M * D := by
  rw [probe_left_smul,probe_left_smul,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hM),
    inv_mul_le_iff₀ hM] at h
  exact h

private lemma unmark {ε : ℝ} (hA : 0 ≤ A) (he : ‖X-U‖ ≤ ε)
    (h : |probe P U A - probe P U 1| ≤ D) :
    |probe P X A - probe P X 1| ≤ 2 * ε + D := by
  have h₁ := (probe_lipschitz P X U hA).trans he
  have h₂ := (probe_lipschitz P X U (zero_le_one : (0:Op Λ) ≤ 1)).trans he
  rw [abs_le] at h₁ h₂ h ⊢
  constructor <;> linarith

theorem response_test_bound (W β : ℝ) (hB : 0 ≤ B) (j : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Λ : Finset ℤ} {ω : ℤ → ℝ} {d : ℕ}
      {A : Op Λ} {z : ℂ}, (∀ i, |ω i| ≤ B) → Outside (box (2*d)) A →
      Test 5 A → ‖z‖ ≤ 1 → |(z * response Λ W ω β A).re| ≤ D / ((d:ℝ)+1)^j := by
  let C := Interaction.cost (budget W β B) 0
  have hc : 0 < C := Real.exp_pos _
  obtain ⟨D,hD,hd⟩ := diameter_constant (splitBound_one hB W β) j
  obtain ⟨E,hE,he⟩ := power_exp zero_lt_one j
  refine ⟨(2*(C*E) + 3*C*((2+5)*D))*5,by positivity,?_⟩
  intro Λ ω d A z hω ho hA hz
  have ho' : Outside (region 0 (d+d)) A := by rw [region_zero,← two_mul]; exact ho
  obtain ⟨U,hu,hU,herr⟩ := marked_local W β hB hω hz Λ d
  have hp : 0 < 3*C := by positivity
  have hs : Supported (region 0 d) ((3*C)⁻¹ • U) := by
    rw [← Complex.coe_smul]
    exact hu.smul _
  have hn : ‖(3*C)⁻¹ • U‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_le_iff₀ hp,mul_one]
    exact hU
  have hx := hd (canSplit_amplitude Λ W β hB hω) hn hs (Set.mem_range_self ∅)
    ho' hA (Outside.one _) (Test.one (by norm_num))
  have hy := unmark hA.nonneg herr (probe_rescale hp _ _ _ hx)
  have hg := (Complex.abs_re_le_norm _).trans ((gibbs_norm_le (H_selfAdjoint Λ W ω)
    β A).trans hA.norm)
  rw [response_test W ω β z hA.nonneg,abs_mul]
  refine (mul_le_mul_of_nonneg_right hy (abs_nonneg _)).trans ?_
  have he' := he d
  rw [mul_one,mul_comm,← le_div_iff₀ (by positivity)] at he'
  refine (mul_le_mul (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he' hc.le) (by norm_num : 0 ≤ (2:ℝ)))
      le_rfl) hg (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

def testLift {Λ : Finset ℤ} (A : Op Λ) := (3:ℝ) • (1 : Op Λ) + (A + star A)

lemma testLift_bound (hA : ‖A‖ ≤ 1) : Test 5 (testLift A) := by
  have hn : ‖A+star A‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_star]
    linarith
  unfold testLift
  constructor
  · have hs : IsSelfAdjoint (A+star A) := by
      rw [isSelfAdjoint_iff,star_add,star_star,add_comm]
    have he := IsSelfAdjoint.neg_algebraMap_norm_le_self _ hs
    rw [Algebra.algebraMap_eq_smul_one] at he
    have hm := smul_le_smul_of_nonneg_right hn (zero_le_one : (0:Op Λ) ≤ 1)
    refine le_trans ?_ (add_le_add le_rfl ((neg_le_neg hm).trans he))
    rw [← neg_smul,← add_smul]
    norm_num
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_one,mul_one,Real.norm_of_nonneg (by norm_num)]
    linarith

lemma testLift_outside (ho : Outside S A) : Outside S (testLift A) := by
  obtain ⟨T,hT,hA⟩ := ho
  rw [testLift,← Complex.coe_smul]
  exact ⟨T,hT,((Supported.one _).smul _).add (hA.add hA.star)⟩

lemma test_recover (f : Op Λ →ₗ[ℂ] ℂ) (h : f 1 = 0) (A : Op Λ) :
    2 * f A = f (testLift A) + (-Complex.I) * f (testLift (Complex.I • A)) := by
  simp only [testLift,← Complex.coe_smul,map_add,map_smul,h,star_smul,Complex.star_def,Complex.conj_I,smul_eq_mul]
  linear_combination (f A - f (star A)) * Complex.I_sq

lemma response_one (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (β : ℝ) :
    response Λ W ω β (1:Op Λ) = 0 := by
  change gibbs _ _ (1 * centered _ _ _) = _
  rw [one_mul,centered,gibbs_sub,gibbs_smul_real,gibbs_one (H_selfAdjoint _ _ _),
    Complex.real_smul,mul_one,gibbs_real (H_selfAdjoint _ _ _) _ (Z_selfAdjoint _ _),sub_self]

private lemma recover_bound (f : Op Λ →ₗ[ℂ] ℂ) (h : f 1 = 0)
    (hA : ‖A‖ ≤ 1) (ho : Outside S A)
    (hb : ∀ {Y : Op Λ} {z : ℂ}, Outside S Y → Test 5 Y → ‖z‖ ≤ 1 → |(z * f Y).re| ≤ D) :
    |(f A).re| ≤ D := by
  have hx := hb (testLift_outside ho) (testLift_bound hA) (by simp : ‖(1:ℂ)‖ ≤ 1)
  rw [one_mul] at hx
  have h' : Outside S (Complex.I • A) := by
    obtain ⟨T,hT,hA'⟩ := ho
    exact ⟨T,hT,hA'.smul _⟩
  have hy := hb (testLift_outside h') (testLift_bound (by
    rw [norm_smul,Complex.norm_I,one_mul]
    exact hA)) (by simp : ‖-Complex.I‖ ≤ 1)
  have he := congrArg Complex.re (test_recover f h A)
  rw [Complex.add_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,
    zero_mul,sub_zero] at he
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith

/-- Connected correlations with the spin at zero decay faster than every
inverse power, even for arbitrary operators supported in both tails. -/
theorem response_bound (W β : ℝ) (hB : 0 ≤ B) (j : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Λ : Finset ℤ} {ω : ℤ → ℝ} {d : ℕ}
      {A : Op Λ}, (∀ i, |ω i| ≤ B) → Outside (box (2*d)) A →
      |(response Λ W ω β A).re| ≤ ‖A‖ * (D / ((d:ℝ)+1)^j) := by
  obtain ⟨D,hD,hd⟩ := response_test_bound W β hB j
  refine ⟨D,hD,?_⟩
  intro Λ ω d A hω ho
  by_cases hA : A = 0
  · simp [hA]
  have hp := norm_pos_iff.mpr hA
  have hs : Outside (box (2*d)) (‖A‖⁻¹ • A) := by
    obtain ⟨T,hT,h⟩ := ho
    rw [← Complex.coe_smul]
    exact ⟨T,hT,h.smul _⟩
  have hn : ‖‖A‖⁻¹ • A‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_cancel₀ hp.ne']
  have he := recover_bound _ (response_one Λ W ω β) hn hs (hd hω)
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul,Complex.smul_re,smul_eq_mul,
    abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp] at he
  exact he

end Mbl.Heisenberg.Thermal
