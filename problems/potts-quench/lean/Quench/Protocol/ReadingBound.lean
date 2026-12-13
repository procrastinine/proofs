module

public import Quench.Protocol.RealPulse

/-!
# Bounds along one pulse

The entropy estimate for a field gives uniform control of an
arbitrary pulse of that field starting at a state of bounded
relative entropy. The mixed expectation estimate applies to any
two such purifications.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace

variable {H J : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {T S : H →ₗ[ℂ] H} {ρ : Density H}
    {D C b R : ℝ} {v w : Columns J H}

structure ReadingBound (ρ : Density H) (T : H →ₗ[ℂ] H) (C b : ℝ) : Prop where
  faithful : ρ.Faithful
  symmetry : T.IsSymmetric
  threshold : b < 1/2
  exponent : 0 ≤ b
  nonnegative : 0 ≤ C
  reading : ∀ ω : Density H, |ω.expect T| ≤ C * (1+ω.relative ρ)^b

variable {κ : Type*} [Fintype κ] {X : κ → H →ₗ[ℂ] H} {K : κ → ℝ}

omit [Fintype J] [FiniteDimensional ℂ H] in
theorem SourceBound.field (h : SourceBound ρ X K b) (hs : ∀ j, (X j).IsSymmetric)
    (c : κ → ℝ) : ReadingBound ρ (field X c) ((∑ j, K j)*‖c‖) b :=
  ⟨h.faithful,field_symmetric hs c,h.threshold,h.exponent,mul_nonneg h.total_nonnegative
    (norm_nonneg c),fun ω => h.linear ω _⟩

omit [Fintype J] [FiniteDimensional ℂ H] [Fintype κ] in
theorem SourceBound.mark (h : SourceBound ρ X K b) (hs : ∀ j, (X j).IsSymmetric)
    (j : κ) : ReadingBound ρ (X j) (K j) b :=
  ⟨h.faithful,hs j,h.threshold,h.exponent,h.nonnegative j,h.reading j⟩

def pulseCap (D C b : ℝ) := entropyCap b (D + C*(1+D)^b) C

def mixedScale (D b : ℝ) := (16*D+40)^b * 2 ^ (1-2*b+1)

namespace BoundedState

theorem nonnegative (h : BoundedState ρ D v) (hρ : ρ.Faithful) : 0 ≤ D :=
  (hρ.supported _).relative_nonneg.trans h.2

theorem mono (h : BoundedState ρ D v) (h' : D ≤ R) : BoundedState ρ R v :=
  ⟨h.1,h.2.trans h'⟩

end BoundedState

namespace ReadingBound

omit [Fintype J] [FiniteDimensional ℂ H] in
theorem mono (h : ReadingBound ρ T C b) (h' : C ≤ R) : ReadingBound ρ T R b where
  faithful := h.faithful
  symmetry := h.symmetry
  threshold := h.threshold
  exponent := h.exponent
  nonnegative := h.nonnegative.trans h'
  reading ω := (h.reading ω).trans (mul_le_mul_of_nonneg_right h'
    (Real.rpow_nonneg (add_nonneg zero_le_one (h.faithful.supported _).relative_nonneg) _))

omit [Fintype J] [FiniteDimensional ℂ H] in
theorem free (h : ReadingBound ρ T C b) : ReadingBound ρ 0 C b where
  faithful := h.faithful
  symmetry := by intro x y; simp
  threshold := h.threshold
  exponent := h.exponent
  nonnegative := h.nonnegative
  reading ω := by
    simp only [State.expect,State.mean,LinearMap.zero_apply,inner_zero_right,zero_re,
      mul_zero,Finset.sum_const_zero,abs_zero]
    exact mul_nonneg h.nonnegative (Real.rpow_nonneg
      (add_nonneg zero_le_one (h.faithful.supported _).relative_nonneg) _)

theorem estimate (h : ReadingBound ρ T C b) :
    EntropyEstimate (columnReduction J ρ) ρ (leftAction J T) C b :=
  entropyEstimate_of_expectation ρ h.symmetry h.reading

theorem mixed (h : ReadingBound ρ T C b) (hv : BoundedState ρ D v) (hw : BoundedState ρ D w) :
    ‖⟪v,leftAction J T w⟫_ℂ‖ ≤ C * mixedScale D b := by
  rw [mixedScale,← mul_assoc]
  exact h.estimate.mixed h.nonnegative h.exponent h.threshold h.faithful hv.1 hw.1 hv.2 hw.2

theorem pulse_bound (h : ReadingBound ρ T C b) (hv : BoundedState ρ D v) (t : ℝ) :
    BoundedState ρ (pulseCap D C b) (pulse ρ h.symmetry t v) := by
  refine ⟨by rw [LinearIsometryEquiv.norm_map,hv.1],?_⟩
  have hc := h.nonnegative
  apply entropy_cap (h.faithful.supported _).relative_nonneg (h.threshold.trans (by norm_num)) hc
  have hi := (le_abs_self _).trans (h.reading (leftState ρ v))
  have hh := hi.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (add_nonneg zero_le_one (h.faithful.supported _).relative_nonneg)
      (add_le_add_right hv.2 _) h.exponent) hc)
  have hl := (neg_le_abs _).trans (h.reading (leftState ρ (pulse ρ h.symmetry t v)))
  linarith [pulse_balance ρ h.symmetry hv.1 t,hv.2]

end ReadingBound

end Quench.Protocol
end
