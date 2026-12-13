module

public import Mbl.Heisenberg.Thermal.Nonzero

/-!
# Perturbing a single field by a complex number

The radius of analyticity of a finite-volume Gibbs expectation can be
chosen independently of volume. In imaginary time a one-site perturbation
has a uniform bound, which keeps the relative Gibbs factor close to the
identity. In particular the complex partition function has no zeros
throughout a fixed neighborhood of the real parameter.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open Matrix Finset NormedSpace Filter
open scoped Matrix.Norms.L2Operator Topology

variable {Λ : Finset ℤ} {G V : Op Λ} {β W B : ℝ} {ω : ℤ → ℝ} {z : ℂ}

def perturbed (G V : Op Λ) (z : ℂ) := exp (-(G + z • V))

def expectation (G V A : Op Λ) (z : ℂ) :=
  trace (perturbed G V z * A) / trace (perturbed G V z)

lemma expectation_diff (h : trace (perturbed G V z) ≠ 0) (A : Op Λ) :
    DifferentiableAt ℂ (expectation G V A) z := by
  let tr := (Matrix.traceLinearMap (Config Λ) ℂ ℂ).toContinuousLinearMap
  have ht : DifferentiableAt ℂ (fun z : ℂ => -(G + z • V)) z :=
    (((hasDerivAt_id' z).differentiableAt.smul_const V).const_add G).neg
  have hp : DifferentiableAt ℂ (perturbed G V) z :=
    (NormedSpace.exp_analytic _).differentiableAt.comp z ht
  have hh : DifferentiableAt ℂ (fun u => trace (perturbed G V u)) z :=
    tr.differentiableAt.comp z hp
  have hh' : DifferentiableAt ℂ (fun u => trace (perturbed G V u * A)) z :=
    tr.differentiableAt.comp z (hp.mul_const A)
  exact hh'.div hh h

lemma expectation_bound (hG : IsSelfAdjoint G)
    (hc : ‖change (β • G) (z • V) 1 - 1‖ ≤ 1/2) :
    trace (perturbed (β • G) V z) ≠ 0 ∧
    ∀ A : Op Λ, ‖expectation (β • G) V A z‖ ≤ 3 * ‖A‖ := by
  let U := change (β • G) (z • V) 1
  let P := perturbed (β • G) V z
  have he : exp ((-β) • G) * U = P := by
    rw [neg_smul]
    exact change_restore _ _
  have hh : ‖gibbs G β U - 1‖ ≤ 1/2 := by
    rw [← gibbs_one hG β,← gibbs_sub]
    exact (gibbs_norm_le hG β _).trans hc
  have hp : 1/2 ≤ ‖gibbs G β U‖ := by
    have h := norm_sub_norm_le (1:ℂ) (gibbs G β U)
    rw [norm_one,norm_sub_rev] at h
    linarith
  have hU : ‖U‖ ≤ 3/2 := by
    have h := norm_le_norm_sub_add U 1
    rw [norm_one] at h
    change ‖U - 1‖ ≤ 1/2 at hc
    linarith
  have ht := (show (0:ℝ) < 1/2 by norm_num).trans_le hp
  have hn : gibbs G β U ≠ 0 := norm_pos_iff.mp ht
  constructor
  · rw [gibbs,he] at hn
    exact (div_ne_zero_iff.mp hn).1
  intro A
  have hx : expectation (β • G) V A z = gibbs G β (U*A) / gibbs G β U := by
    rw [gibbs,gibbs,← mul_assoc,he,div_div_div_cancel_right₀ (partition_ne hG β)]
    rfl
  rw [hx,norm_div,div_le_iff₀ ht]
  refine (gibbs_norm_le hG β _).trans ((norm_mul_le _ _).trans
    ((mul_le_mul_of_nonneg_right hU (norm_nonneg A)).trans ?_))
  linarith [mul_le_mul_of_nonneg_left hp (norm_nonneg A)]

def siteDirection (Λ : Finset ℤ) (W β : ℝ) (i : ℤ) : Op Λ :=
  (β*W/2) • Z Λ i

lemma site_imaginary (W β : ℝ) (hB : 0 ≤ B) (hω : ∀ i, |ω i| ≤ B)
    (Λ : Finset ℤ) (i : ℤ) (z : ℂ) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ‖imag (β • H Λ W ω) (z • siteDirection Λ W β i) s‖ ≤
      ‖z‖ * (2 * (|β*W/2| * Interaction.cost (budget W (2*β) B) 0)) := by
  let F := interactions Λ W (2*β) ∅ hω
  have he : F.generator = β • H Λ W ω := by
    change generator Λ W ω (2*β) ∅ = _
    rw [generator_empty,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have ha : Supported (region i 0) (z • siteDirection Λ W β i) := by
    rw [siteDirection,← Complex.coe_smul]
    exact (((Z_supported _ _).smul _).smul _).mono (by simp)
  rw [← he]
  refine (F.imag_bound (budget_nonneg hB _ _) ha hs).trans ?_
  have hc : 0 ≤ Interaction.cost (budget W (2*β) B) 0 := (Real.exp_pos _).le
  have hn : ‖z • siteDirection Λ W β i‖ ≤ ‖z‖ * |β*W/2| := by
    rw [siteDirection,norm_smul,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (abs_nonneg _) (Z_norm_le _ _)) (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn hc)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem site_radius (W β : ℝ) (hB : 0 ≤ B) :
    ∃ R : ℝ, 0 < R ∧ ∀ {Λ : Finset ℤ} {ω : ℤ → ℝ} {i : ℤ} {z : ℂ},
      (∀ k, |ω k| ≤ B) → ‖z‖ ≤ R →
      let G := β • H Λ W ω
      let V := siteDirection Λ W β i
      trace (perturbed G V z) ≠ 0 ∧ ∀ A : Op Λ, ‖expectation G V A z‖ ≤ 3*‖A‖ := by
  let C := 2 * (|β*W/2| * Interaction.cost (budget W (2*β) B) 0)
  have hc : 0 ≤ C := by unfold C Interaction.cost; positivity
  have h : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ * C * Real.exp (‖z‖ * C) < 1/2 := by
    have ht : Continuous (fun z : ℂ => ‖z‖ * C * Real.exp (‖z‖ * C)) := by fun_prop
    exact ht.continuousAt.eventually (gt_mem_nhds (by simp))
  obtain ⟨R,hR,hr⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp h
  refine ⟨R,hR,?_⟩
  intro Λ ω i z hω hz
  exact expectation_bound (H_selfAdjoint _ _ _)
    ((change_distance (mul_nonneg (norm_nonneg z) hc)
      (fun _ hs => site_imaginary W β hB hω Λ i z hs)).trans
      (@hr z (by simpa using hz)).le)

end Mbl.Heisenberg.Thermal
