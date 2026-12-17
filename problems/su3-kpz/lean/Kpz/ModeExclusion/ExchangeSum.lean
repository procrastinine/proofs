import Kpz.ModeExclusion.PulseSeries

/-!
# A quantitative exchange test with a single scalar mark

For the mark of rank a and spectral coordinate −i the static
overlap has a closed form. The pulse estimate needs bounded
transfers at fixed time and the dilating spin covariance.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}
variable {r : ℝ≥0}


variable {d a : ℕ}

def exchangeSigma (d a : ℕ) := Real.sqrt ((a:ℝ)*(d-a)) / d

def exchangeFloor (d a : ℕ) := 96*(a:ℝ)*(d-a)/(Real.exp 1 ^ 2*((d:ℝ)^2-1)^2)

lemma exchangeSigma_pos (ha : 1 ≤ a) (had : a < d) : 0 < exchangeSigma d a := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le a) had
  have hp : 0 < (a:ℝ) := by exact_mod_cast ha
  have hs : 0 < (d:ℝ)-a := sub_pos.mpr (by exact_mod_cast had)
  unfold exchangeSigma
  positivity

lemma exchangeFloor_pos (ha : 1 ≤ a) (had : a < d) : 0 < exchangeFloor d a := by
  have hd : 1 < (d:ℝ) := by exact_mod_cast ha.trans_lt had
  have hp : 0 < (a:ℝ) := by exact_mod_cast ha
  have hs : 0 < (d:ℝ)-a := sub_pos.mpr (by exact_mod_cast had)
  have hd' : 0 < (d:ℝ)^2-1 := by nlinarith
  unfold exchangeFloor
  positivity

lemma exchangeOverlap_unit (d a : ℕ) :
    exchangeOverlap d a 1 0 1 = 4*((a:ℝ)*(d-a))/(d*(d^2-1)) * (Real.exp 1)⁻¹ := by
  have he : (∫ x in (0:ℝ)..1, (1-x)*Real.exp (-x)) = (Real.exp 1)⁻¹ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=fun x => x*Real.exp (-x)) _ ((show Continuous fun x : ℝ => (1-x)*Real.exp (-x)
        by fun_prop).intervalIntegrable _ _)]
    · simp [Real.exp_neg]
    · intro x _
      convert (hasDerivAt_id' x).mul (hasDerivAt_id' x).neg.exp using 1
      simp only [Pi.neg_apply]
      ring
  unfold exchangeOverlap
  simp only [zero_pow (by decide : 2 ≠ 0),one_pow,zero_add,mul_one,he]

lemma exchangeFloor_eq (ha : 1 ≤ a) (had : a < d) :
    6 * exchangeOverlap d a 1 0 1 ^ 2 / exchangeSigma d a ^ 2 = exchangeFloor d a := by
  have hd : 1 < (d:ℝ) := by exact_mod_cast ha.trans_lt had
  have hp : 0 < (a:ℝ) := by exact_mod_cast ha
  have hs : 0 < (d:ℝ)-a := sub_pos.mpr (by exact_mod_cast had)
  have hd' : 0 < (d:ℝ)^2-1 := by nlinarith
  have hd'' : 0 < (d:ℝ) := by linarith
  rw [exchangeOverlap_unit]
  unfold exchangeSigma exchangeFloor
  rw [div_pow (Real.sqrt _),Real.sq_sqrt (by positivity)]
  field_simp
  ring

variable {Z : Process Ω} {f D : ℝ → ℝ}

theorem StationaryBlock.sum_lower (h : StationaryBlock μ Z 1)
    (hs : SpinScale (spin μ Z) f D)
    (hc : Conserved h.evolution h.static.triple.Z)
    {Y : ℕ → Lp ℝ 2 μ} {c σ : ℝ}
    (hy : Witness h.evolution h.static.triple.Q Y c σ) (hp : 0 < σ) :
    LowerGrid (6*c^2/σ^2) (sumTest (statistic μ (change Z))) := by
  apply h.block_field.positive (f:=f) (D:=D) _ hc hy hp
  refine ⟨hs.weight,hs.finite,hs.mass,hs.grows,hs.sublinear,fun t ht x => ?_⟩
  rw [h.correlation_eq ht.le,h.correlation_eq le_rfl]
  exact hs.covariance t ht x

/-- The scalar assumptions concern the static unit increments and
their two endpoint transfers at each fixed time. -/
theorem exchange_sum_lower (ha : 1 ≤ a) (had : a < d)
    (h : StationaryBlock μ Z 1) (hm : Measurable f) (hi : Integrable f) (hn : (∫ y, f y) = 1)
    (he : ∀ t, 0 < t → ∀ x, spin μ Z t x = ∫ y, f y * spin μ Z 0 (x-t^(2/3:ℝ)*y))
    (hc : ∀ t, 0 ≤ t → ∃ C : ℝ, ∀ n : ℕ,
      ‖h.evolution t (∑ i ∈ range n,h.static.triple.Z i) -
        h.evolution 0 (∑ i ∈ range n,h.static.triple.Z i)‖ ≤ C)
    (L : ℕ → Lp ℝ 2 μ)
    (hL : ∀ i j : ℕ, ⟪L i,L j⟫ = if i=j then exchangeSigma d a^2 else 0)
    (hp : ∀ i j : ℕ, ⟪h.static.triple.Q i,L j⟫ = if i=j then exchangeOverlap d a 1 0 1 else 0)
    (ht : ∀ t, 0 ≤ t → ∃ C : ℝ, ∀ n : ℕ,
      ‖h.evolution t (∑ i ∈ range n,L i) - ∑ i ∈ range n,L i‖ ≤ C) :
    LowerGrid (exchangeFloor d a) (sumTest (statistic μ (change Z))) := by
  rw [← exchangeFloor_eq ha had]
  have hs := exchangeSigma_pos ha had
  exact h.sum_lower (spinScale_of_power (a:=2/3) (by norm_num) (by norm_num) hm hi hn he)
    (conserved_of_transfer hc) (witness_of_density L hs.le hL hp ht) hs

end Kpz.ModeExclusion
