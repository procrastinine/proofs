import Kpz.ThermalCorrected.ProbeComparison

/-!
# Current transport with an approximate derivative identity

An auxiliary spin is allowed to depend on the observation time and
the momentum. The change in current needs to agree with the derivative
of the transported spin only to inverse-time precision. The comparison
to the physical dynamics uses real autocorrelations, so boundary terms
can be compared on a finite interval.
-/

noncomputable section
open MeasureTheory Filter Set Kpz.ThermalCurrent
open scoped Topology InnerProductSpace ENNReal

namespace Kpz.ThermalTransport

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : ℝ → H →L[ℂ] H} {P : Set ℝ → H →L[ℂ] H}

namespace timeSum

/-- A measured current in a second space, for instance a finite wave
in a Gibbs state with an incoming boundary interaction. -/
structure Probe {μ : Measure ℝ} (F : Realization μ) (T D : ℝ) where
  H : Type
  [space : NormedAddCommGroup H]
  [innerSpace : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  V : ℝ → H →L[ℂ] H
  group : Inputs.UGroup V
  x : H
  close : Close T D V x F.V F.x

attribute [instance] Probe.space Probe.innerSpace Probe.complete

/-- The current at the output is measured in the same Hilbert space.
The residual in its balance equation has norm at most D/T. -/
structure Transported {μ : Measure ℝ} {F : Realization μ} {T D : ℝ} (P : Probe F T D) where
  b : P.H
  y : P.H
  z : P.H
  derivative : ∀ t, HasDerivAt (fun u => P.V u b) (P.V t y) t
  error : ‖y-(z-P.x)‖ ≤ D/T

variable {μ : Measure ℝ} {F : Realization μ} {T D : ℝ} {R : Probe F T D}
    (W : Transported R)

/-- Measuring the output and paying for a time derivative bounds the
physical low-frequency projection. -/
theorem Transported.projection (hD : 0 ≤ D) (hT : 0 < T) {w : ℝ}
    (hw : 0 ≤ w) (ht : T*w ≤ 1/2) :
    T * ‖F.P (Icc (-w) w) F.x‖ ≤ 2 * (‖timeSum R.V T W.z‖ + 2*‖W.b‖ + 2*D) := by
  have h := R.close.symm.bound F.group R.group hD hT.le le_rfl
  have he := (norm_le R.group hT.le (W.y-(W.z-R.x))).trans
    (mul_le_mul_of_nonneg_left W.error hT.le)
  rw [sub R.group,sub R.group,mul_div_cancel₀ _ hT.ne'] at he
  rw [mul_div_cancel₀ _ hT.ne'] at h
  have hh := norm_le_norm_sub_add (timeSum R.V T R.x) (timeSum R.V T W.z)
  rw [norm_sub_rev] at hh
  have hh' := norm_le_norm_sub_add
    (timeSum R.V T W.z - timeSum R.V T R.x) (timeSum R.V T W.y)
  rw [norm_sub_rev _ (timeSum R.V T W.y)] at hh'
  exact (timeSum.projection F.group F.spectral hT.le hw ht F.x).trans
    (mul_le_mul_of_nonneg_left (by linarith [boundary R.group W.derivative T]) (by norm_num))

def growthCost (M D a : ℝ) := 2*(M+shellCost M a+D)+D

theorem growthCost_pos {M D a : ℝ} (hM : 0 < M) (hD : 0 ≤ D) (ha : a < 1) :
    0 < growthCost M D a := by
  have := shellCost_pos hM ha
  unfold growthCost
  positivity

/-- If the outgoing wave has the same physical correlations to the
stated accuracy, its overlap estimate has constants independent of
the size of the finite system. -/
theorem Transported.pair (hD : 0 ≤ D) (hT : 1 ≤ T)
    (hz : Close T D R.V W.z F.V F.x)
    {M a : ℝ} (hM : 0 < M) (ha₀ : 0 ≤ a) (ha : a < 1/2)
    (hu : ∀ w : ℝ, 0 < w → ‖F.P (Icc (-w) w) F.x‖ ≤ M*w^a)
    {w : ℝ} (hw : 0 < w) :
    ‖⟪R.x,W.b⟫_ℂ‖ ≤
      (T*‖F.P (Icc (-w) w) F.x‖ + shellCost M a*w^(a-1) + D)*‖W.b‖/T +
      shortCost (growthCost M D a) a*T^(1-2*a) := by
  have ha₁ : a < 1 := by linarith
  have hc := shellCost_pos hM ha₁
  have hT₀ := zero_lt_one.trans_le hT
  have hh := fun t ht => growth F.group F.spectral F.x hM ha₁ hu (T:=t) ht
  have hx := R.close.growth R.group F.group hD hT ha₀ ha₁.le hh
  have ho := hz.growth R.group F.group hD hT ha₀ ha₁.le hh
  have hy (t : ℝ) (ht : 0 < t) (htt : t ≤ T) :
      ‖timeSum R.V t W.y‖ ≤ growthCost M D a*t^(1-a) := by
    have he := (norm_le R.group ht.le (W.y-(W.z-R.x))).trans
      (mul_le_mul_of_nonneg_left W.error ht.le)
    rw [sub R.group,sub R.group] at he
    have h : t^a ≤ T := by
      apply le_trans (Real.rpow_le_rpow ht.le htt ha₀)
      simpa using Real.rpow_le_rpow_of_exponent_le hT ha₁.le
    have h₀ : t*(D/T) ≤ D*t^(1-a) := by
      rw [Real.rpow_sub ht,Real.rpow_one,mul_div_assoc',mul_div_assoc',div_le_div_iff₀ hT₀
        (by positivity),mul_comm t D]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    refine (norm_le_norm_sub_add _ (timeSum R.V t W.z - timeSum R.V t R.x)).trans ?_
    unfold growthCost
    linarith [ho t ht htt,hx t ht htt,norm_sub_le (timeSum R.V t W.z) (timeSum R.V t R.x)]
  have he := R.close.bound R.group F.group hD hT₀.le le_rfl
  rw [mul_div_cancel₀ _ hT₀.ne'] at he
  refine (pairing R.group W.derivative R.x (growthCost_pos hM hD ha₁) ha hT₀
    (fun t ht htt => (hx t ht htt).trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
    hy).trans (add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (he.trans (add_le_add (split F.group F.spectral F.x hM ha₁ hu hT₀.le hw)
        le_rfl)) (norm_nonneg _)) hT₀.le) le_rfl)
  unfold growthCost
  linarith

end timeSum

end Kpz.ThermalTransport
