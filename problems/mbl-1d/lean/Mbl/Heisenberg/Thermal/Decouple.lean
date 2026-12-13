module

public import Mbl.Heisenberg.Thermal.Bonds

/-!
# The Gibbs expectation after cutting the two boundary bonds

A normalized expectation in the disconnected system agrees exactly with
the expectation in the smaller volume. This identity lets us compare
Gibbs states on different volumes using only estimates in one volume.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open Finset Matrix NormedSpace Mbl.LateTime
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {Λ Γ : Finset ℤ} {W β B : ℝ} {ω : ℤ → ℝ} {p : ℤ} {q : ℕ}

theorem amplitude_empty (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (β : ℝ) :
    amplitude Λ W ω β ∅ = weight (H Λ W ω) β := by
  rw [amplitude,generator_empty,weight,neg_div,neg_smul]

theorem probe_weight {G : Op Λ} (hG : IsSelfAdjoint G) (β : ℝ) (A : Op Λ) :
    probe (weight G β) A 1 = (gibbs G β A).re := by
  rw [probe,mass_one,numerator_eq,mul_one,(weight_selfAdjoint hG β).star_eq,
    weight_sq,trace_mul_comm,gibbs,partition hG,Complex.div_ofReal_re]

theorem probe_amplitude (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (β : ℝ) (A : Op Λ) :
    probe (amplitude Λ W ω β ∅) A 1 = (gibbs (H Λ W ω) β A).re := by
  rw [amplitude_empty,probe_weight (H_selfAdjoint _ _ _)]

theorem generator_decoupled (h : region p q ⊆ Γ) (W : ℝ) (ω : ℤ → ℝ) (β : ℝ) :
    generator Γ W ω β (remove ∅ p q) = (β/2) • (embed h (H (region p q) W ω) +
      embed sdiff_subset (H (Γ \ region p q) W ω)) := by
  rw [eq_sub_of_add_eq (H_split h W ω).symm,smul_sub,← generator_empty,
    contact,crossing,sum_filter,Finset.smul_sum,generator,generator,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  by_cases hj : i+1 ∈ Γ
  · have he : i ∈ remove ∅ p q ↔ ¬ (i ∈ region p q ↔ i+1 ∈ region p q) := by
      simp only [remove,mem_insert,notMem_empty,mem_region]
      grind
    simp only [hj,true_and,← he]
    by_cases hc : i ∈ remove ∅ p q <;> simp [bond,hc]
  · simp [bond,exchange,hj]

theorem embed_weight (h : Λ ⊆ Γ) (G : Op Λ) (β : ℝ) :
    embed h (weight G β) = weight (embed h G) β := by
  let : NormedAlgebra ℚ (Op Λ) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [weight,NormedSpace.map_exp _ (continuous_embed h),weight,
    ← Complex.coe_smul,map_smul,Complex.coe_smul]

theorem amplitude_decoupled (h : region p q ⊆ Γ) (W : ℝ) (ω : ℤ → ℝ) (β : ℝ) :
    amplitude Γ W ω β (remove ∅ p q) =
      embed h (weight (H (region p q) W ω) β) *
        embed sdiff_subset (weight (H (Γ \ region p q) W ω) β) := by
  let : NormedAlgebra ℚ (Op Γ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hc := (embed_supported h (H (region p q) W ω)).commute
    (embed_supported sdiff_subset (H (Γ \ region p q) W ω)) Finset.disjoint_sdiff
  rw [amplitude,generator_decoupled h,embed_weight,embed_weight,weight,weight,
    neg_div,neg_smul,neg_smul,smul_add,neg_add,
    NormedSpace.exp_add_of_commute
      ((hc.smul_left (β / 2)).smul_right (β / 2)).neg_left.neg_right]

theorem probe_embed_product (h : Λ ⊆ Γ) (P A : Op Λ) {Y : Op Γ}
    (hY : Outside Λ Y) (hne : Y ≠ 0) :
    probe (embed h P * Y) (embed h A) 1 = probe P A 1 := by
  have hΓ : (Fintype.card (Config Γ) : ℝ) ≠ 0 := by positivity
  have hΛ : (Fintype.card (Config Λ) : ℝ) ≠ 0 := by positivity
  have hD : normalizedTrace (Y*1*star Y) ≠ 0 := by
    rw [normalizedTrace,← mass_eq]
    exact div_ne_zero (mass_pos hne).ne' hΓ
  rw [probe,mass,← div_div_div_cancel_right₀ hΓ,
    numerator_product (embed_supported h P) hY (embed_supported h A) (Outside.one Λ) zero_le_one,
    numerator_product (embed_supported h P) hY (Supported.one Λ) (Outside.one Λ) zero_le_one,
    mul_div_mul_right _ _ hD,one_mul,← map_star,← map_mul,← map_mul,
    normalizedTrace_embed,normalizedTrace_embed,normalizedTrace,normalizedTrace,
    div_div_div_cancel_right₀ hΛ,probe,numerator_eq,mass_eq,mul_one]

theorem probe_decoupled (h : region p q ⊆ Γ) (W : ℝ) (ω : ℤ → ℝ) (β : ℝ)
    (A : Op (region p q)) :
    probe (amplitude Γ W ω β (remove ∅ p q)) (embed h A) 1 =
      (gibbs (H (region p q) W ω) β A).re := by
  let : NormedAlgebra ℚ (Op Γ) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [amplitude_decoupled h,probe_embed_product,probe_weight (H_selfAdjoint _ _ _)]
  · exact ⟨_,Finset.disjoint_sdiff,embed_supported _ _⟩
  · rw [embed_weight]
    exact (NormedSpace.isUnit_exp _).ne_zero

end Mbl.Heisenberg.Thermal
