import Kpz.Profile.LimitAverage

/-!
# Singular cost of a row product

For a row with unit-modulus eigenvalue, the conditional squared distance
from the identity admits the same singular weight as the phase. A bound
for a single mark controls the total cost of an arbitrary list quadratically
in the number of marks. This proves integrability before exchanging the
order of the list and spectral averages.
-/
noncomputable section
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ProbabilityTheory
namespace Kpz.Profile

open Kpz.Fibre Kpz.Setting Kpz.Rows Kpz.Transport Kpz.ZeroMomentum

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {κ : Kernel ℝ Ω} {F : ℝ × Ω → X → ℂ}
variable {N C : ℝ}

def markCost (F : ℝ × Ω → X → ℂ) (u : X) (p : ℝ × Ω) : ℝ :=
  ‖1 - F p u‖^2 / 2 / Dk p.1^2

def productCost (F : ℝ × Ω → X → ℂ) (s : Sample X) (p : ℝ × Ω) : ℝ :=
  ‖1 - sampleProduct (F p) s‖^2 / 2 / Dk p.1^2

def quantumCost (N : ℝ) (κ : Kernel ℝ Ω) (F : ℝ × Ω → X → ℂ) (s : Sample X) : ℝ :=
  (∫ p, productCost F s p ∂brillouin ⊗ₘ κ) / N^2

/-- Integrability and a size estimate only for the individual rows,
with no conditions on the number of factors or their separation. -/
structure RowBound (N C : ℝ) (κ : Kernel ℝ Ω) (F : ℝ × Ω → X → ℂ) : Prop where
  measurable : Measurable (Function.uncurry F)
  unit : ∀ p x, ‖F p x‖ = 1
  integrable : ∀ u, Integrable (markCost F u) (brillouin ⊗ₘ κ)
  size : ∀ u, (∫ p, markCost F u p ∂brillouin ⊗ₘ κ) ≤ C*N^2

omit [MeasurableSpace X] in
private lemma product_distance {f : X → ℂ} (hu : ∀ x, ‖f x‖ = 1) (s : Sample X) :
    ‖1-sampleProduct f s‖^2 ≤ (s.1:ℝ) * ∑ i ∈ Finset.range s.1, ‖1-f (s.2 i)‖^2 := by
  have hb (m : ℕ) :
      ‖1 - ∏ i ∈ Finset.range m, f (s.2 i)‖ ≤ ∑ i ∈ Finset.range m, ‖1-f (s.2 i)‖ := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ,Finset.sum_range_succ]
      let z := ∏ i ∈ Finset.range m, f (s.2 i)
      have hz : ‖z‖ = 1 := norm_sampleProduct hu (m,s.2)
      refine (norm_sub_le_norm_sub_add_norm_sub _ z _).trans (add_le_add ih ?_)
      change ‖z-z*f (s.2 m)‖ ≤ _
      rw [← mul_one z, mul_assoc, one_mul, ← mul_sub, norm_mul,hz,one_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hb s.1) 2).trans ?_
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range s.1) (fun _ => (1:ℝ))
    (fun i => ‖1-f (s.2 i)‖)

namespace RowBound

lemma product_measurable (h : RowBound N C κ F) :
    Measurable (Function.uncurry (productCost F)) := by
  have hf := joint_sampleProduct h.measurable
  exact (((((measurable_const (a := (1:ℂ))).sub hf).norm.pow_const 2).div_const 2).div
    ((Dk_continuous.measurable.comp (measurable_fst.comp measurable_snd)).pow_const 2))

lemma product_le (h : RowBound N C κ F) (s : Sample X) (p : ℝ × Ω) :
    productCost F s p ≤ (s.1:ℝ) * ∑ i ∈ Finset.range s.1, markCost F (s.2 i) p := by
  unfold productCost markCost
  rw [← Finset.sum_div, ← Finset.sum_div, ← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (product_distance (h.unit p) s) (by norm_num)) (sq_nonneg _)

theorem product_integrable (h : RowBound N C κ F) (s : Sample X) :
    Integrable (productCost F s) (brillouin ⊗ₘ κ) := by
  have hi := integrable_finsetSum (Finset.range s.1) fun i _ => h.integrable (s.2 i)
  have hm := h.product_measurable.comp (measurable_prodMk_left (x := s) (β := ℝ × Ω))
  change Measurable (productCost F s) at hm
  refine (hi.const_mul (s.1:ℝ)).mono' hm.aestronglyMeasurable (.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (by unfold productCost; positivity : 0 ≤ productCost F s p)]
  exact h.product_le s p

theorem product_size (h : RowBound N C κ F) (s : Sample X) :
    (∫ p, productCost F s p ∂brillouin ⊗ₘ κ) ≤ C*N^2*(s.1:ℝ)^2 := by
  have hi := integrable_finsetSum (Finset.range s.1) fun i _ => h.integrable (s.2 i)
  refine (integral_mono (h.product_integrable s) (hi.const_mul (s.1:ℝ)) (h.product_le s)).trans ?_
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => h.integrable (s.2 i))]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _
    (fun i _ => h.size (s.2 i))) (by positivity : 0 ≤ (s.1:ℝ))).trans_eq ?_
  rw [Finset.card_range,nsmul_eq_mul]
  ring

theorem cost_le (h : RowBound N C κ F) (hN : 0 < N) (hC : 0 < C) (s : Sample X) :
    |quantumCost N κ F s| ≤ C*(1+(s.1:ℝ))^2 := by
  rw [quantumCost,abs_of_nonneg (div_nonneg (integral_nonneg
    (fun p => by unfold productCost; positivity)) (sq_nonneg _)),div_le_iff₀ (by positivity)]
  refine (h.product_size s).trans ?_
  rw [mul_right_comm C]
  gcongr
  linarith

/-- The product cost is jointly integrable over the lists and the
conditional spectral law, despite the squared dispersion in the denominator. -/
theorem joint_integrable (h : RowBound N C κ F)
    (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν] :
    Integrable (Function.uncurry (productCost F)) ((sampleLaw r ν).prod (brillouin ⊗ₘ κ)) := by
  rw [integrable_prod_iff h.product_measurable.aestronglyMeasurable]
  refine ⟨.of_forall h.product_integrable, ?_⟩
  have hm := h.product_measurable.norm.aestronglyMeasurable (μ := (sampleLaw r ν).prod
    (brillouin ⊗ₘ κ))
  have hi := (sample_moment (sample_length r ν) 2).1
  refine (hi.const_mul (|C| * N^2)).mono' hm.integral_prod_right' (.of_forall fun s => ?_)
  have hs (p : ℝ × Ω) : 0 ≤ productCost F s p := by unfold productCost; positivity
  change ‖∫ p, ‖productCost F s p‖ ∂brillouin ⊗ₘ κ‖ ≤ _
  simp_rw [fun p => Real.norm_of_nonneg (hs p)]
  rw [Real.norm_of_nonneg (integral_nonneg hs)]
  apply (h.product_size s).trans
  gcongr
  · exact le_abs_self _
  · linarith

theorem quantum_integrable (h : RowBound N C κ F)
    (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν] :
    Integrable (quantumCost N κ F) (sampleLaw r ν) :=
  ((h.joint_integrable r ν).integral_prod_left).div_const _

end RowBound
end Kpz.Profile
