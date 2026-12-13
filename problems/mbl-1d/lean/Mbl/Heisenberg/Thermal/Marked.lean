module

public import Mbl.Heisenberg.Thermal.Limit

/-!
# Recovering ordinary correlations from positive tests

To put an insertion next to a positive test in the ordinary Gibbs trace,
evolve the insertion through one half of the Gibbs exponential. This
imaginary-time evolution preserves locality up to an exponentially small
error that is uniform in the finite volume.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {Λ : Finset ℤ} {G P X U A : Op Λ} {W β B M : ℝ} {ω : ℤ → ℝ}

lemma probe_lipschitz (P X U : Op Λ) (hA : 0 ≤ A) :
    |probe P X A - probe P U A| ≤ ‖X-U‖ := by
  rw [show probe P X A - probe P U A = probe P (X-U) A by
    rw [probe,probe,probe,numerator_eq,numerator_eq,numerator_eq,
      sub_mul,trace_sub,Complex.sub_re,sub_div]]
  exact probe_bound _ _ hA

lemma probe_left_smul (P X A : Op Λ) (c : ℝ) :
    probe P (c • X) A = c * probe P X A := by
  rw [probe,numerator_eq,smul_mul_assoc,trace_smul,Complex.smul_re,smul_eq_mul,
    mul_div_assoc,probe,numerator_eq]

lemma probe_amplitude_marked (hG : IsSelfAdjoint G) (β : ℝ) (X A : Op Λ) :
    numerator (weight G β) (imag ((β/2) • G) X 1) A / mass (weight G β) 1 =
      (gibbs G β (A*X)).re := by
  let L := (β/2) • G
  have h : weight G β = exp (-L) := by rw [weight,neg_div,neg_smul]
  have he := Mbl.Transport.exp_tilt_cancel L 1
  rw [one_smul,neg_one_smul,← h] at he
  have hi : imag L X 1 = exp L * X * weight G β := by
    rw [imag,one_smul,neg_one_smul,h]
  change numerator _ (imag L X 1) _ / _ = _
  rw [hi,numerator_eq,mass_one,(weight_selfAdjoint hG β).star_eq,← mul_assoc,
    ← mul_assoc,mul_assoc (exp L * X),weight_sq,trace_mul_cycle,← mul_assoc,
    ← mul_assoc,show weight G β * exp L = 1 from
      mul_eq_one_comm.mp he,one_mul,mul_assoc X,trace_mul_comm,mul_assoc,
    gibbs,partition hG,Complex.div_ofReal_re]

lemma mass_weight (hG : IsSelfAdjoint G) (β : ℝ) (A : Op Λ) :
    mass (weight G β) A / mass (weight G β) 1 = (gibbs G β A).re := by
  rw [mass_eq,mass_one,(weight_selfAdjoint hG β).star_eq,
    trace_mul_cycle,weight_sq,gibbs,partition hG,Complex.div_ofReal_re]

lemma probe_marked (hG : IsSelfAdjoint G) (β : ℝ) (X : Op Λ) (hA : 0 ≤ A) :
    probe (weight G β) (imag ((β/2) • G) X 1) A * (gibbs G β A).re =
      (gibbs G β (A*X)).re := by
  rw [← mass_weight hG,← mul_div_assoc,← numerator_probe _ hA,
    probe_amplitude_marked hG]

lemma probe_marked_one (hG : IsSelfAdjoint G) (β : ℝ) (X : Op Λ) :
    probe (weight G β) (imag ((β/2) • G) X 1) 1 = (gibbs G β X).re := by
  rw [probe,probe_amplitude_marked hG,one_mul]

lemma response_test (W : ℝ) (ω : ℤ → ℝ) (β : ℝ) (z : ℂ) (hA : 0 ≤ A) :
    let G := H Λ W ω
    let X := imag (generator Λ W ω β ∅) (z • Z Λ 0) 1
    let P := amplitude Λ W ω β ∅
    (z * response Λ W ω β A).re =
      (probe P X A - probe P X 1) * (gibbs G β A).re := by
  dsimp only
  have hG := H_selfAdjoint Λ W ω
  have h := IsSelfAdjoint.of_nonneg hA
  rw [amplitude_empty,generator_empty,sub_mul,probe_marked hG _ _ hA,
    probe_marked_one hG,mul_smul_comm,gibbs_smul,gibbs_smul]
  change (z * gibbs _ _ (A * centered _ _ _)).re = _
  rw [centered,mul_sub,mul_smul_comm,mul_one,gibbs_sub,gibbs_smul_real,
    Complex.real_smul,gibbs_real hG β (Z_selfAdjoint _ _),
    mul_sub,← mul_assoc z,Complex.sub_re]
  congr 1
  rw [← gibbs_real hG β h, Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]

/-- A local approximation with a volume-independent norm bound and error. -/
lemma marked_local (W β : ℝ) (hB : 0 ≤ B) (hω : ∀ i, |ω i| ≤ B)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (Λ : Finset ℤ) (d : ℕ) :
    let C := Interaction.cost (budget W β B) 0
    let X := imag (generator Λ W ω β ∅) (z • Z Λ 0) 1
    ∃ U : Op Λ, Supported (region 0 d) U ∧ ‖U‖ ≤ 3*C ∧
      ‖X-U‖ ≤ C * Real.exp (-(d:ℝ)) := by
  let F := interactions Λ W β ∅ hω
  have ht : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have ha : Supported (region 0 0) (z • Z Λ 0) :=
    ((Z_supported _ _).smul _).mono (by simp)
  have hn : ‖z • Z Λ 0‖ ≤ 1 := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Z_norm_le _ _)).trans hz
  have hh := F.imag_bound (budget_nonneg hB _ _) ha ht
  have he := F.imag_locality (budget_nonneg hB _ _) ha ht d
  rw [Nat.zero_add] at he
  have hc : 0 < Interaction.cost (budget W β B) 0 := Real.exp_pos _
  have he' := he.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left hc.le hn) (Real.exp_pos _).le)
  refine ⟨_,F.imag_window_supported 0 d (ha.mono (region_mono _ (Nat.zero_le d))) 1,?_,he'⟩
  have he'' := he'.trans (mul_le_of_le_one_right hc.le
    (Real.exp_le_one_iff.mpr (by simp)))
  have hh' := hh.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hc.le hn) (by norm_num))
  refine (norm_le_norm_sub_add _ (imag F.generator (z • Z Λ 0) 1)).trans ?_
  rw [norm_sub_rev]
  exact (add_le_add he'' hh').trans_eq (by ring)

end Mbl.Heisenberg.Thermal
