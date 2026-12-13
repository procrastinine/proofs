module

public import Mbl.Probability.PowerLaw
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Conditional interval bounds after discarding coordinates

A subsystem may retain only some random fields and rescale them. Even
for correlated fields, the joint law on the retained coordinates still
has the required conditional concentration. We first recover a regular
conditional law from tests against events involving the other fields.
It suffices to use rational intervals in this construction.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Filter
open scoped ENNReal Topology

namespace Mbl.Probability

variable {ρ β κ : ℝ}

lemma intervalBound_of_rat {ν : Measure ℝ} (hρ : 0 ≤ ρ) (hβ : 0 ≤ β)
    (h : ∀ a b : ℚ, (a : ℝ) ≤ b →
      ν (Set.Icc (a : ℝ) b) ≤ powerLaw ρ β ((b : ℝ) - a)) :
    IntervalBound ν (powerLaw ρ β) := by
  intro x y hxy
  have hc : Continuous fun t : ℝ => powerLaw ρ β (y - x + 2 * t) := by
    have hp : Continuous (powerLaw ρ β) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_rpow_const hβ))
    exact hp.comp (by fun_prop)
  have ht : Tendsto (fun t : ℝ => powerLaw ρ β (y - x + 2 * t)) (𝓝[>] 0)
      (𝓝 (powerLaw ρ β (y - x))) := by
    simpa using hc.continuousWithinAt (s := Set.Ioi 0) (x := 0) |>.tendsto
  refine ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun t hpos => ?_)
  change 0 < t at hpos
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (show x - t < x by linarith)
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (show y < y + t by linarith)
  have hab : (a : ℝ) ≤ b := by linarith
  refine (measure_mono (Set.Icc_subset_Icc ha'.le hb.le)).trans ((h a b hab).trans ?_)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (sub_nonneg.mpr hab) (by linarith) hβ) hρ)

/-- Tests against every event in the conditioning variable suffice to
control its regular conditional distribution. -/
theorem intervalBound_condDistrib_of_inter {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} [IsFiniteMeasure μ] {U : X → Y} {V : X → ℝ}
    (hu : Measurable U) (hv : Measurable V) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β)
    (h : ∀ a b : ℝ, a ≤ b → ∀ B : Set Y, MeasurableSet B →
      μ ({x | V x ∈ Set.Icc a b} ∩ (U ⁻¹' B)) ≤
        powerLaw ρ β (b-a) * μ (U ⁻¹' B)) :
    ∀ᵐ y ∂μ.map U, IntervalBound (condDistrib V U μ y) (powerLaw ρ β) := by
  let K := condDistrib V U μ
  have hk : (μ.map U) ⊗ₘ K = μ.map (fun x => (U x, V x)) :=
    compProd_map_condDistrib hu.aemeasurable hv.aemeasurable
  have he (a b : ℚ) : ∀ᵐ y ∂μ.map U, (a : ℝ) ≤ b →
      K y (Set.Icc (a : ℝ) b) ≤ powerLaw ρ β ((b : ℝ) - a) := by
    by_cases hab : (a : ℝ) ≤ b
    · have hh : (fun y => K y (Set.Icc (a : ℝ) b)) ≤ᵐ[μ.map U]
          fun _ => powerLaw ρ β ((b : ℝ) - a) := by
        apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (K.measurable_coe measurableSet_Icc)
        intro B hB _
        rw [← Measure.compProd_apply_prod hB measurableSet_Icc, hk,
          Measure.map_apply (hu.prodMk hv) (hB.prod measurableSet_Icc), setLIntegral_const,
          Measure.map_apply hu hB]
        change μ ((U ⁻¹' B) ∩ {x | V x ∈ Set.Icc (a : ℝ) b}) ≤ _
        rw [Set.inter_comm]
        exact h _ _ hab B hB
      exact hh.mono fun _ h _ => h
    · exact Eventually.of_forall fun _ he => (hab he).elim
  have ha := ae_all_iff.mpr fun a => ae_all_iff.mpr (he a)
  exact ha.mono fun _ hh => intervalBound_of_rat hρ hβ hh

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

/-- Erase one coordinate while keeping the original index set. -/
def eraseField (i : I) (x : I → ℝ) := update x i 0

lemma measurable_eraseField (i : I) : Measurable (eraseField i) := by
  refine Measurable.of_eval fun j => ?_
  by_cases h : j = i
  · subst j
    simp [eraseField]
  · simp only [eraseField, update_of_ne h]
    exact measurable_pi_apply j

lemma measurable_replace (i : I) :
    Measurable (fun p : (I → ℝ) × ℝ => update p.1 i p.2) := by
  refine Measurable.of_eval fun j => ?_
  by_cases h : j = i
  · subst j
    simpa [update_self] using (measurable_snd : Measurable (Prod.snd : (I → ℝ) × ℝ → ℝ))
  · simp only [update_of_ne h]
    exact (measurable_pi_apply j).comp measurable_fst

variable {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ] {i : I} {j : J}

/-- Recover a resampling with a conditional interval bound from joint
probability inequalities. The test B is an arbitrary measurable event
in the other coordinates. -/
theorem conditionalBound_of_inter (hρ : 0 ≤ ρ) (hβ : 0 ≤ β)
    (h : ∀ a b : ℝ, a ≤ b → ∀ B : Set (I → ℝ), MeasurableSet B →
      μ ({x | x i ∈ Set.Icc a b} ∩ (eraseField i ⁻¹' B)) ≤
        powerLaw ρ β (b-a) * μ (eraseField i ⁻¹' B)) :
    ConditionalBound μ i (powerLaw ρ β) := by
  let X := eraseField i
  let Y (x : I → ℝ) := x i
  have hx : Measurable X := measurable_eraseField _
  have hy : Measurable Y := measurable_pi_apply _
  let K := condDistrib Y X μ
  have hk : (μ.map X) ⊗ₘ K = μ.map (fun x => (X x, Y x)) :=
    compProd_map_condDistrib hx.aemeasurable hy.aemeasurable
  refine ⟨fun x => K (X x), ?_, ?_⟩
  · refine ae_of_ae_map (p := fun y => IntervalBound (K y) (powerLaw ρ β)) hx.aemeasurable ?_
    exact intervalBound_condDistrib_of_inter hx hy hρ hβ h
  · intro S hS
    let U := fun p : (I → ℝ) × ℝ => update p.1 i p.2
    have hu : Measurable U := measurable_replace _
    have ht := hS.preimage hu
    have hs : (fun x => (X x,Y x)) ⁻¹' (U ⁻¹' S) = S := by
      ext x
      simp [U, X, Y, eraseField]
    calc
      μ S = ((μ.map X) ⊗ₘ K) (U ⁻¹' S) := by
        rw [hk, Measure.map_apply (hx.prodMk hy) ht, hs]
      _ = _ := by
        rw [Measure.compProd_apply ht, lintegral_map (Kernel.measurable_kernel_prodMk_left ht) hx]
        simp only [Set.preimage_preimage, U, X, eraseField, update_idem]

omit [IsProbabilityMeasure μ] in
/-- If changing coordinate i leaves an observation fixed and expands a
scalar coordinate by at least κ, interval probabilities of that scalar
are controlled on every event of the observation. -/
theorem ConditionalBound.inter_preimage (hi : ConditionalBound μ i (powerLaw ρ β))
    (hκ : 0 < κ) {Y : Type*} [MeasurableSpace Y] {U : (I → ℝ) → Y} {V : (I → ℝ) → ℝ}
    (hu : Measurable U) (hv : Measurable V)
    (hfix : ∀ x t, U (update x i t) = U x)
    (hexp : ∀ x s t, κ * |s - t| ≤ |V (update x i s) - V (update x i t)|)
    (a b : ℝ) (hab : a ≤ b) (B : Set Y) (hB : MeasurableSet B) :
    μ ({x | V x ∈ Set.Icc a b} ∩ (U ⁻¹' B)) ≤
      powerLaw (ρ / κ ^ β) β (b-a) * μ (U ⁻¹' B) := by
  refine hi.section_inter (hv measurableSet_Icc) (hB.preimage hu) ?_ ?_
  · intro x t ht
    change U (update x i t) ∈ B at ht
    rw [hfix] at ht
    exact ht
  · intro x _ ν hν
    have hb := sub_nonneg.mpr hab
    have hh : powerLaw ρ β ((b-a)/κ) = powerLaw (ρ / κ ^ β) β (b-a) := by
      rw [powerLaw, powerLaw, Real.div_rpow hb hκ.le]
      congr 1
      ring
    rw [← hh]
    apply hν.of_diameter (by positivity)
    intro s hs t ht
    change V (update x i s) ∈ Set.Icc a b at hs
    change V (update x i t) ∈ Set.Icc a b at ht
    rw [le_div_iff₀ hκ, mul_comm]
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) hκ.le).trans
      ((hexp x s t).trans (abs_le.mpr ⟨?_, ?_⟩)) <;> linarith [hs.1, hs.2, ht.1, ht.2]

/-- A measurable map whose j-th component expands the i-th field by
at least κ, while its other components are unchanged. Arbitrary
dependence on the remaining fields is allowed. -/
theorem ConditionalBound.projection (hi : ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) (hκ : 0 < κ) {F : (I → ℝ) → J → ℝ} (hF : Measurable F)
    (hfix : ∀ x t, eraseField j (F (update x i t)) = eraseField j (F x))
    (hexp : ∀ x s t, κ * |s - t| ≤ |F (update x i s) j - F (update x i t) j|) :
    ConditionalBound (μ.map F) j (powerLaw (ρ / κ ^ β) β) := by
  have : IsProbabilityMeasure (μ.map F) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr (by infer_instance)
  refine conditionalBound_of_inter (by positivity) hβ ?_
  intro a b hab B hB
  have he : MeasurableSet {x : J → ℝ | x j ∈ Set.Icc a b} :=
    (measurable_pi_apply j) measurableSet_Icc
  have hx := hB.preimage (measurable_eraseField j)
  rw [Measure.map_apply hF (he.inter hx), Measure.map_apply hF hx, Set.preimage_inter]
  exact hi.inter_preimage hκ ((measurable_eraseField j).comp hF)
    ((measurable_pi_apply j).comp hF) hfix hexp a b hab B hB

end Mbl.Probability
