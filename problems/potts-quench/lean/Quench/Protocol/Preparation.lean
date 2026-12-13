module

public import Quench.Protocol.Variational

/-!
# Entropy of a preparation

A sublinear expectation bound absorbs the relative entropy on
the right. This argument uses the same estimate at the reference
state to control the change of the partition function.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

def entropyCap (b L K : ℝ) : ℝ := max (2*(1+L)) ((2*K)^((1-b)⁻¹))

theorem entropy_cap {D b L K : ℝ} (hd : 0 ≤ D) (hb : b < 1) (hk : 0 ≤ K)
    (h : D ≤ L + K*(1+D)^b) : D ≤ entropyCap b L K := by
  have hp : 0 < 1+D := by positivity
  apply le_trans (show D ≤ 1+D by linarith)
  by_cases h₁ : 1+D ≤ 2*(1+L)
  · exact le_max_of_le_left h₁
  refine le_max_of_le_right ?_
  rw [Real.le_rpow_inv_iff_of_pos hp.le (by positivity) (sub_pos.mpr hb),
    Real.rpow_sub hp,Real.rpow_one,div_le_iff₀ (Real.rpow_pos_of_pos hp _)]
  linarith

variable {ι α : Type*} [Fintype α] {W : ι → Marks α} {C b R : ℝ} {i : ι}
    {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype J] {σ ρ : State J H} {T : H →ₗ[ℂ] H} {s p K : ℝ}

theorem AngleBound.scale_nonnegative (h : AngleBound W C b) (hr : 0 ≤ R) :
    0 ≤ fieldScale α C b R := by
  have hc := h.constant
  have hn := normalizer_pos h.threshold
  unfold fieldScale
  positivity

theorem GibbsShift.partition_lower (h : GibbsShift ρ σ T s p)
    (hf : ∀ ω : State J H, |ω.expect T| ≤ K * (1+ω.relative ρ)^b) :
    -(|s| * K) ≤ Real.log p := by
  have h₀ : |ρ.expect T| ≤ K := by simpa [State.relative] using hf ρ
  apply le_trans _ ((neg_abs_le (s * ρ.expect T)).trans h.lower)
  rw [abs_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _))

theorem GibbsShift.prepared (h : GibbsShift ρ σ T s p) (hρ : ρ.Faithful)
    (hb : b < 1) (hk : 0 ≤ K)
    (hf : ∀ ω : State J H, |ω.expect T| ≤ K * (1+ω.relative ρ)^b) :
    σ.relative ρ ≤ entropyCap b (|s| * K) (|s| * K) := by
  apply entropy_cap (hρ.supported _).relative_nonneg hb (by positivity)
  conv_lhs => rw [h.entropy]
  have h₁ := le_abs_self (s * σ.expect T)
  rw [abs_mul] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (hf σ) (abs_nonneg _))
  linarith [h.partition_lower hf]

theorem FieldSeries.prepared (hf : FieldSeries W i ρ T R) (ha : AngleBound W C b)
    (hr : 0 ≤ R) (hρ : ρ.Faithful) (h : GibbsShift ρ σ T s p) :
    σ.relative ρ ≤ entropyCap b (|s| * fieldScale α C b R) (|s| * fieldScale α C b R) :=
  h.prepared hρ (ha.threshold.trans (by norm_num)) (ha.scale_nonnegative hr) (hf.reading ha hr hρ)

theorem FieldSeries.partition_lower (hf : FieldSeries W i ρ T R) (ha : AngleBound W C b)
    (hr : 0 ≤ R) (hρ : ρ.Faithful) (h : GibbsShift ρ σ T s p) :
    Real.exp (-(|s| * fieldScale α C b R)) ≤ p :=
  (Real.le_log_iff_exp_le h.positive).mp (h.partition_lower (hf.reading ha hr hρ))

end Quench.Protocol
end
