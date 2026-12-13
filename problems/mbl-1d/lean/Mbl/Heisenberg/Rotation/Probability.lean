module

public import Mbl.Heisenberg.Rotation.Field
public import Mbl.Intervals.Joint

/-!
# Probability of a nonresonant field interval

A transition changing a spin at i has an energy difference of slope
±W as the field at i varies. This gives a conditional bound even after
observing the fields outside the interval.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset Function MeasureTheory Mbl.Probability Mbl.Probability.Front Mbl.Intervals
open scoped ENNReal

variable {I : Finset ℤ} {W δ : ℝ} {P : Measure (ℤ → ℝ)} [IsProbabilityMeasure P]

lemma local_energy_measurable (I : Finset ℤ) (W : ℝ) (x : Config I) :
    Measurable[localSpace field (I : Set ℤ)] (fun ω => energy I W ω x) := by
  let _ : MeasurableSpace (ℤ → ℝ) := localSpace field (I : Set ℤ)
  apply Finset.measurable_sum
  intro i _
  have hm : Measurable (fun ω : ℤ → ℝ => ω i.val) := by
    intro E hE
    exact site_le_local (σ := field) (s := (I : Set ℤ)) (i := i.val) i.property _
      ⟨E,hE,rfl⟩
  exact ((measurable_const.mul hm).div_const _).mul measurable_const

lemma clean_measurable (I : Finset ℤ) (W δ : ℝ) :
    MeasurableSet[localSpace field (I : Set ℤ)] {ω | Clean I W δ ω} := by
  let _ : MeasurableSpace (ℤ → ℝ) := localSpace field (I : Set ℤ)
  simp only [Clean, Set.ofPred_forall]
  refine MeasurableSet.iInter fun s => MeasurableSet.iInter fun r =>
    MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le measurable_const (continuous_abs.measurable.comp
    ((local_energy_measurable I W s).sub (local_energy_measurable I W r)))

lemma energy_update (x : Config I) (W : ℝ) (ω : ℤ → ℝ) (i : ↥I) (s t : ℝ) :
    energy I W (update ω i.val s) x - energy I W (update ω i.val t) x =
      W * (s - t) / 2 * Memory.Ising.spin i x := by
  rw [energy, energy, ← sum_sub_distrib, sum_eq_single i]
  · simp only [update_self]
    ring
  · intro j _ hj
    have hn : j.val ≠ i.val := fun h => hj (Subtype.ext h)
    rw [update_of_ne hn, update_of_ne hn, sub_self]
  · simp

lemma gap_secant (hW : 0 < W) {x y : Config I} {i : ↥I} (hi : x i ≠ y i)
    (S : Set (ℤ → ℝ)) :
    SecantOn (fun ω => energy I W ω x - energy I W ω y) i.val W S := by
  intro ω s t _ _
  rw [sub_sub_sub_comm, energy_update, energy_update, ← mul_sub, abs_mul, abs_div, abs_mul,
    abs_of_pos hW, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hd : |Memory.Ising.spin i x - Memory.Ising.spin i y| = 2 := by
    unfold Memory.Ising.spin
    cases hx : x i <;> cases hy : y i <;> simp [hx,hy] at hi ⊢ <;> norm_num
  rw [hd]
  exact le_of_eq (by ring)

lemma pair_upper (hW : 0 < W) (hδ : 0 ≤ δ)
    (hP : ∀ i ∈ I, ConditionalBound P i (powerLaw (1/2) 1)) (x y : Config I) :
    LocalUpper field P (I : Set ℤ)
      {ω | x ≠ y ∧ |energy I W ω x - energy I W ω y| < δ} (δ/W) := by
  intro V hv
  by_cases h : x = y
  · simp [h]
    positivity
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let S := {ω | x ≠ y ∧ |energy I W ω x - energy I W ω y| < δ}
  have hm : MeasurableSet S := by
    simp only [S, ne_eq, h, not_false_eq_true, true_and]
    apply localSpace_le field_le (I : Set ℤ)
    let _ : MeasurableSpace (ℤ → ℝ) := localSpace field (I : Set ℤ)
    exact measurableSet_lt (continuous_abs.measurable.comp
      ((local_energy_measurable I W x).sub (local_energy_measurable I W y))) measurable_const
  have hb : P (S ∩ V) ≤ powerLaw (1/2) 1 (2*δ/W) * P V :=
    (hP i.val i.property).section_inter hm (localSpace_le field_le _ _ hv)
      (fun ω v => (exterior hv (i := i.val) i.property ω v).mp)
      (fun ω _ ν hν => (gap_secant hW hi S).section_bound hν hW hδ (fun _ h => h.2.le) ω)
  have ha := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hb
  rwa [Real.rpow_one, show (1/2:ℝ)*(2*δ/W) = δ/W by ring,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg hδ hW.le)] at ha

/-- A classical gap estimate with no dependence on the ambient chain. -/
theorem clean_upper (hW : 0 < W) (hδ : 0 ≤ δ)
    (hP : ∀ i ∈ I, ConditionalBound P i (powerLaw (1/2) 1)) :
    LocalUpper field P (I : Set ℤ) {ω | ¬ Clean I W δ ω} (4^I.card * (δ/W)) := by
  let F : Config I × Config I → Set (ℤ → ℝ) :=
    fun p => {ω | p.1 ≠ p.2 ∧ |energy I W ω p.1 - energy I W ω p.2| < δ}
  have hbound := LocalUpper.union (E := F) univ (fun _ => δ/W)
    (fun p _ => pair_upper hW hδ hP p.1 p.2)
  refine (hbound.restrict ?_).mono (le_of_eq ?_)
  · intro ω hω
    change ¬ Clean I W δ ω at hω
    unfold Clean at hω
    push Not at hω
    obtain ⟨x,y,hxy,hg⟩ := hω
    exact Set.mem_iUnion₂.mpr ⟨(x,y),mem_univ _,hxy,hg⟩
  · rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod]
    have he : Fintype.card (Config I) = 2^I.card := by
      change Fintype.card (↥I → Bool) = _
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    rw [he, ← mul_pow]
    norm_num

theorem clean_lower (hW : 0 < W) (hδ : 0 ≤ δ)
    (hP : ∀ i ∈ I, ConditionalBound P i (powerLaw (1/2) 1)) :
    LocalLower field P (I : Set ℤ) {ω | Clean I W δ ω} (1 - 4^I.card * (δ/W)) := by
  intro V hv
  have hfail := clean_upper hW hδ hP V hv
  have hp := measureReal_inter_add_sdiff (μ := P) (s := V)
    (localSpace_le field_le _ _ (clean_measurable I W δ))
  rw [Set.inter_comm V, Set.sdiff_eq, Set.inter_comm V] at hp
  rw [sub_mul, one_mul, sub_le_iff_le_add]
  exact hp.ge.trans (add_le_add le_rfl hfail)

end Mbl.Heisenberg.Rotation

