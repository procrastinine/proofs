module

public import Quench.Protocol.Expectations

/-!
# The Gibbs variational inequality for a field

The logarithm of a Gibbs state changes by a multiple of the field
and a scalar normalization. Taking its expectation and using entropy
nonnegativity gives a one-sided inequality. Fields of both signs
give the bound on the absolute reading. The same calculation below
bounds the entropy of the prepared state itself.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace

variable {J K H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype J] {σ ρ : State J H} {T : H →ₗ[ℂ] H} {s p : ℝ}

structure GibbsShift (ρ σ : State J H) (T : H →ₗ[ℂ] H) (s p : ℝ) : Prop where
  faithful : σ.Faithful
  positive : 0 < p
  change : ∀ x, σ.logForm x = ρ.logForm x + s * (⟪x,T x⟫_ℂ).re - Real.log p * ‖x‖^2

theorem GibbsShift.mean (h : GibbsShift ρ σ T s p) (ω : State J H) :
    ω.logMean σ = ω.logMean ρ + s * ω.expect T - Real.log p := by
  rw [← ω.mean_logForm σ,← ω.mean_logForm ρ,State.expect]
  have ht : ω.mean σ.logForm = ω.mean ρ.logForm +
      s * ω.mean (fun x => (⟪x,T x⟫_ℂ).re) -
        Real.log p * ω.mean (fun x => ‖x‖^2) := by
    simp only [State.mean,h.change,mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.mul_sum,mul_left_comm s,mul_left_comm (Real.log p)]
  rwa [ω.mean_norm_sq,mul_one] at ht

theorem GibbsShift.balance (h : GibbsShift ρ σ T s p) (ω : State J H) :
    s * ω.expect T = ω.relative ρ - ω.relative σ + Real.log p := by
  rw [State.relative,State.relative,h.mean]
  ring

theorem GibbsShift.variational (h : GibbsShift ρ σ T s p) (ω : State J H) :
    s * ω.expect T ≤ ω.relative ρ + Real.log p := by
  rw [h.balance]
  exact add_le_add (sub_le_self _ (h.faithful.supported _).relative_nonneg) le_rfl

theorem GibbsShift.entropy (h : GibbsShift ρ σ T s p) :
    σ.relative ρ = s * σ.expect T - Real.log p := by
  rw [h.balance,show σ.relative σ = 0 by simp [State.relative],sub_zero,add_sub_cancel_right]

theorem GibbsShift.lower (h : GibbsShift ρ σ T s p) :
    s * ρ.expect T ≤ Real.log p := by
  simpa [State.relative] using h.variational ρ

theorem GibbsShift.exp_lower (h : GibbsShift ρ σ T s p) :
    Real.exp (-|s| * |ρ.expect T|) ≤ p := by
  rw [← Real.le_log_iff_exp_le h.positive,neg_mul,← abs_mul]
  exact (neg_abs_le _).trans h.lower

variable {ι α : Type*} [Fintype α] {W : ι → Marks α} {C b R : ℝ} {i : ι}

def FieldSeries (W : ι → Marks α) (i : ι) (ρ : State J H) (T : H →ₗ[ℂ] H) (R : ℝ) :=
  ∀ s : ℝ, ∃ (σ : State J H) (p : ℝ) (c : Profile α), GibbsShift ρ σ T s p ∧
    BoundedField c (|s| * R) ∧ (p:ℂ) = partition (W i) c

def fieldScale (α : Type*) [Fintype α] (C b R : ℝ) :=
  4 * (2 * (C * normalizer b * Fintype.card α * R))

theorem FieldSeries.reading (h : FieldSeries W i ρ T R) (ha : AngleBound W C b)
    (hr : 0 ≤ R) (hρ : ρ.Faithful) (ω : State J H) :
    |ω.expect T| ≤ fieldScale α C b R * (1+ω.relative ρ)^b := by
  apply ha.reading hr i (hρ.supported _).relative_nonneg
  intro t ht
  by_cases hω : 0 ≤ ω.expect T
  · obtain ⟨σ,p,c,hs,hc,he⟩ := h t
    rw [abs_of_pos ht] at hc
    rw [abs_of_nonneg hω]
    exact ⟨c,hc,p,hs.positive,he,hs.variational ω⟩
  obtain ⟨σ,p,c,hs,hc,he⟩ := h (-t)
  rw [abs_neg,abs_of_pos ht] at hc
  rw [abs_of_neg (lt_of_not_ge hω),mul_neg,← neg_mul]
  exact ⟨c,hc,p,hs.positive,he,hs.variational ω⟩

theorem FieldSeries.estimate [Fintype K] [FiniteDimensional ℂ H]
    {ρ : Density H} (h : FieldSeries W i ρ T R) (ha : AngleBound W C b)
    (hr : 0 ≤ R) (hρ : ρ.Faithful) (ht : T.IsSymmetric) :
    EntropyEstimate (columnReduction K ρ) ρ (leftAction K T) (fieldScale α C b R) b :=
  entropyEstimate_of_expectation ρ ht (h.reading ha hr hρ)

end Quench.Protocol
end
