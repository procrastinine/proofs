module

public import Quench.Protocol.Generators

/-!
# A finite list of fields

Individual expectation estimates extend to any real linear
combination. The coefficient norm is the maximum, with the sum
of the individual constants as the prefactor.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace ComplexConjugate

variable {J H κ : Type*} [Fintype J] [Fintype κ]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ : State J H} {X : κ → H →ₗ[ℂ] H} {K : κ → ℝ} {b : ℝ}

def field (X : κ → H →ₗ[ℂ] H) (c : κ → ℝ) := ∑ j, (c j:ℂ) • X j

theorem field_sub (X : κ → H →ₗ[ℂ] H) (c d : κ → ℝ) :
    field X (c-d) = field X c - field X d := by
  simp [field,sub_smul,Finset.sum_sub_distrib]

theorem field_symmetric (hX : ∀ j, (X j).IsSymmetric) (c : κ → ℝ) :
    (field X c).IsSymmetric := by
  intro x y
  simp only [field,LinearMap.sum_apply,sum_inner,inner_sum]
  exact Finset.sum_congr rfl fun j _ =>
    ((hX j).smul (show conj (c j:ℂ) = c j from conj_ofReal _)) x y

theorem State.expect_field (ω : State J H) (X : κ → H →ₗ[ℂ] H) (c : κ → ℝ) :
    ω.expect (field X c) = ∑ j, c j * ω.expect (X j) := by
  simp only [expect,mean,field,LinearMap.sum_apply,LinearMap.smul_apply,inner_sum,
    inner_smul_right,re_sum,mul_re,ofReal_im,ofReal_re,zero_mul,sub_zero,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

structure SourceBound (ρ : State J H) (X : κ → H →ₗ[ℂ] H) (K : κ → ℝ) (b : ℝ) : Prop where
  faithful : ρ.Faithful
  threshold : b < 1/2
  exponent : 0 ≤ b
  nonnegative : ∀ j, 0 ≤ K j
  reading : ∀ j (ω : State J H), |ω.expect (X j)| ≤ K j * (1+ω.relative ρ)^b

omit [Fintype κ] in
theorem AngleBound.sources {ι α : Type*} [Fintype α] {W : ι → Marks α} {i : ι}
    {R : κ → ℝ} {C : ℝ} (h : AngleBound W C b) (hρ : ρ.Faithful)
    (hr : ∀ j, 0 ≤ R j) (hf : ∀ j, FieldSeries W i ρ (X j) (R j)) :
    SourceBound ρ X (fun j => fieldScale α C b (R j)) b :=
  ⟨hρ,h.threshold,h.exponent,fun j => h.scale_nonnegative (hr j),
    fun j => (hf j).reading h (hr j) hρ⟩

namespace SourceBound

theorem total_nonnegative (h : SourceBound ρ X K b) : 0 ≤ ∑ j, K j :=
  Finset.sum_nonneg fun j _ => h.nonnegative j

theorem linear (h : SourceBound ρ X K b) (ω : State J H) (c : κ → ℝ) :
    |ω.expect (field X c)| ≤ (∑ j, K j)*‖c‖ * (1+ω.relative ρ)^b := by
  rw [ω.expect_field,Finset.sum_mul,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  have h₀ := h.nonnegative j
  have hd := (h.faithful.supported ω).relative_nonneg
  rw [abs_mul,← Real.norm_eq_abs,mul_comm (K j),mul_assoc]
  exact mul_le_mul (norm_le_pi_norm c j) (h.reading j ω) (abs_nonneg _) (norm_nonneg _)

theorem difference (h : SourceBound ρ X K b) (ω : State J H) (c d : κ → ℝ) :
    |ω.expect (field X c) - ω.expect (field X d)| ≤
      (∑ j, K j) * ‖c-d‖ * (1+ω.relative ρ)^b := by
  rw [← ω.expect_sub,← field_sub]
  exact h.linear ω _

theorem initial (h : SourceBound ρ X K b) {σ : State J H} {p : ℝ} {c : κ → ℝ}
    (hg : GibbsShift ρ σ (field X c) (-1) p) {R : ℝ} (hc : ‖c‖ ≤ R) :
    σ.relative ρ ≤ entropyCap b ((∑ j, K j)*R) ((∑ j, K j)*R) := by
  have hi := h.total_nonnegative
  have hr := (norm_nonneg _).trans hc
  have hf (ω : State J H) : |ω.expect (field X c)| ≤ (∑ j, K j)*R * (1+ω.relative ρ)^b :=
    (h.linear ω c).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hi)
      (Real.rpow_nonneg (add_nonneg zero_le_one (h.faithful.supported ω).relative_nonneg) _))
  simpa using hg.prepared h.faithful (h.threshold.trans (by norm_num)) (by positivity) hf

end SourceBound

end Quench.Protocol
end
