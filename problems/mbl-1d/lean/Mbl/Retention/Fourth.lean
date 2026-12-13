module

public import Mbl.Retention.Moments

/-!
# The fourth moment of a sum of independent charges

For centered independent random variables with unit variance the
fourth moment of their sum depends only on the number of terms and
the individual fourth moments. They may have different distributions.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset

namespace Mbl.Retention

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma power_integrable {f : Ω → ℝ} (hf : MemLp f 4 μ) {m : ℕ} (hm : m ≤ 4) :
    Integrable (fun ω => f ω ^ m) μ := by
  have h : MemLp f m μ := hf.mono_exponent (by exact_mod_cast hm)
  apply (integrable_norm_iff (h.aestronglyMeasurable.pow m)).mp
  simpa only [Pi.pow_apply, norm_pow] using h.integrable_norm_pow'

private lemma add_moments {f g : Ω → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ)
    (h : IndepFun f g μ) (hf0 : ∫ ω, f ω ∂μ = 0) (hg0 : ∫ ω, g ω ∂μ = 0) :
    (∫ ω, (f ω + g ω)^2 ∂μ) = (∫ ω, (f ω)^2 ∂μ) + (∫ ω, (g ω)^2 ∂μ) ∧
    (∫ ω, (f ω + g ω)^4 ∂μ) = (∫ ω, (f ω)^4 ∂μ)
      + 6 * (∫ ω, (f ω)^2 ∂μ) * (∫ ω, (g ω)^2 ∂μ) + (∫ ω, (g ω)^4 ∂μ) := by
  have hind (a b : ℕ) : IndepFun (fun ω => f ω ^ a) (fun ω => g ω ^ b) μ :=
    h.comp (measurable_id'.pow_const a) (measurable_id'.pow_const b)
  have hi {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) :
      Integrable (fun ω => f ω ^ a * g ω ^ b) μ :=
    (hind a b).integrable_mul (power_integrable hf ha) (power_integrable hg hb)
  have he (a b : ℕ) : (∫ ω, f ω ^ a * g ω ^ b ∂μ) =
      (∫ ω, f ω ^ a ∂μ) * (∫ ω, g ω ^ b ∂μ) :=
    (hind a b).integral_mul_eq_mul_integral (hf.aestronglyMeasurable.pow a)
      (hg.aestronglyMeasurable.pow b)
  constructor
  · have h2 (ω : Ω) : (f ω + g ω)^2 =
        f ω ^ 2 + 2 * (f ω ^ 1 * g ω ^ 1) + g ω ^ 2 := by ring
    have hi2 := (hi (a := 1) (b := 1) (by decide) (by decide)).const_mul 2
    have hsum : Integrable (fun ω => f ω ^ 2 + 2 * (f ω ^ 1 * g ω ^ 1)) μ :=
      (power_integrable hf (by decide)).add hi2
    simp_rw [h2]
    rw [integral_add hsum (power_integrable hg (by decide)),
      integral_add (power_integrable hf (by decide)) hi2, integral_const_mul, he]
    simp [hf0]
  · have h4 (ω : Ω) : (f ω + g ω)^4 =
        f ω ^ 4 + 4 * (f ω ^ 3 * g ω ^ 1) + 6 * (f ω ^ 2 * g ω ^ 2)
          + 4 * (f ω ^ 1 * g ω ^ 3) + g ω ^ 4 := by ring
    have hi31 := (hi (a := 3) (b := 1) (by decide) (by decide)).const_mul 4
    have hi22 := (hi (a := 2) (b := 2) (by decide) (by decide)).const_mul 6
    have hi13 := (hi (a := 1) (b := 3) (by decide) (by decide)).const_mul 4
    have hs1 : Integrable (fun ω => f ω ^ 4 + 4 * (f ω ^ 3 * g ω ^ 1)) μ :=
      (power_integrable hf le_rfl).add hi31
    have hs2 : Integrable (fun ω => f ω ^ 4 + 4 * (f ω ^ 3 * g ω ^ 1)
        + 6 * (f ω ^ 2 * g ω ^ 2)) μ := hs1.add hi22
    have hs3 : Integrable (fun ω => f ω ^ 4 + 4 * (f ω ^ 3 * g ω ^ 1)
        + 6 * (f ω ^ 2 * g ω ^ 2) + 4 * (f ω ^ 1 * g ω ^ 3)) μ := hs2.add hi13
    simp_rw [h4]
    rw [integral_add hs3 (power_integrable hg le_rfl), integral_add hs2 hi13,
      integral_add hs1 hi22, integral_add (power_integrable hf le_rfl) hi31,
      integral_const_mul, integral_const_mul, integral_const_mul, he, he, he]
    simp [hf0, hg0, mul_assoc]

/-- The centered second and fourth moment identities for finite sums. -/
theorem sum_moments {Z : ι → Ω → ℝ} (h : iIndepFun Z μ)
    (hm : ∀ i, Measurable (Z i)) (h4 : ∀ i, MemLp (Z i) 4 μ)
    (h0 : ∀ i, ∫ ω, Z i ω ∂μ = 0) (h2 : ∀ i, ∫ ω, (Z i ω)^2 ∂μ = 1)
    (s : Finset ι) :
    (∫ ω, (∑ i ∈ s, Z i ω)^2 ∂μ) = s.card ∧
    (∫ ω, (∑ i ∈ s, Z i ω)^4 ∂μ)
      = (∑ i ∈ s, ∫ ω, (Z i ω)^4 ∂μ) + 3*s.card*((s.card : ℝ)-1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : MemLp (fun ω => ∑ j ∈ s, Z j ω) 4 μ :=
      memLp_finsetSum s fun j _ => h4 j
    have hcen : ∫ ω, (∑ j ∈ s, Z j ω) ∂μ = 0 := by
      rw [integral_finsetSum s (fun j _ => (h4 j).integrable (by norm_num))]
      simp [h0]
    have hind : IndepFun (fun ω => ∑ j ∈ s, Z j ω) (Z i) μ := by
      simpa only [← Finset.sum_apply] using h.indepFun_finsetSum_of_notMem hm hi
    obtain ⟨ha,hb⟩ := add_moments hs (h4 i) hind hcen (h0 i)
    have he (ω : Ω) : (∑ j ∈ insert i s, Z j ω) = (∑ j ∈ s, Z j ω) + Z i ω := by
      rw [sum_insert hi, add_comm]
    simp_rw [he, ha, hb, ih.1, ih.2, h2, sum_insert hi, card_insert_of_notMem hi, Nat.cast_add,
      Nat.cast_one]
    exact ⟨trivial, by ring⟩

end Mbl.Retention
