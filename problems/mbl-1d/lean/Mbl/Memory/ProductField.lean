module

public import Mbl.Memory.Region
public import Mbl.Probability.Concentration

/-!
# Conditional local spacing for arbitrary finite state spaces

A local classical energy difference needs two independent words on the
changing region and one shared word on its boundary. The estimate below
allows a different alphabet and a different field coupling at each site.

-/

@[expose] public section

noncomputable section

namespace Mbl.Memory

open Matrix
open scoped Matrix.Norms.L2Operator

open Ising

namespace ProductSystem

open MeasureTheory Mbl.Probability
open scoped ENNReal

variable {I : Type*} [Fintype I] {σ : I → Type*} {S T : Finset I}
    {W : Config σ → ℝ} {z : (i : I) → σ i → ℝ}

/-- A diagonal interaction plus arbitrary diagonal one-site fields. -/
def energy (W : Config σ → ℝ) (z : (i : I) → σ i → ℝ) (h : I → ℝ) (x : Config σ) : ℝ :=
  W x + ∑ i, z i (x i) * h i

theorem energy_influence (hW : Influence W S T) (hst : S ⊆ T)
    (z : (i : I) → σ i → ℝ) (h : I → ℝ) : Influence (energy W z h) S T := by
  intro x y hxy u v huv hxu hyv
  simp only [energy, add_sub_add_comm (W _) _ (W _), ← Finset.sum_sub_distrib,
    hW x y hxy u v huv hxu hyv]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · simp only [hxu i (hst hi), hyv i (hst hi)]
  · simp only [hxy i hi, huv i hi, sub_self]

theorem energy_measurable (W : Config σ → ℝ) (z : (i : I) → σ i → ℝ) (x : Config σ) :
    Measurable (fun h => energy W z h x) :=
  measurable_const.add (Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (measurable_pi_apply i))

variable [DecidableEq I]

theorem energy_update (W : Config σ → ℝ) (z : (i : I) → σ i → ℝ)
    (x : Config σ) (h : I → ℝ) (i : I) (s t : ℝ) :
    energy W z (Function.update h i s) x - energy W z (Function.update h i t) x =
      z i (x i) * (s - t) := by
  rw [energy, energy, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i]
  · simp [mul_sub]
  · intro j _ hji
    simp [Function.update_of_ne hji]
  · simp

variable {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]
    {Q : ℝ → ℝ≥0∞} {κ δ : ℝ}

theorem energy_pair_measure (W : Config σ → ℝ) {x y : Config σ} {i : I}
    (hi : ConditionalBound μ i Q) (hz : κ ≤ |z i (x i) - z i (y i)|)
    (hκ : 0 < κ) (hδ : 0 ≤ δ) :
    μ {h | |energy W z h x - energy W z h y| ≤ δ} ≤ Q (2 * δ / κ) := by
  have hF := (energy_measurable W z x).sub (energy_measurable W z y)
  refine hi.small_ball hκ hδ hF ?_
  intro h s t
  rw [sub_sub_sub_comm, energy_update, energy_update, ← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)

variable [∀ i, Fintype (σ i)]

omit [Fintype I] in
theorem word_card {q : ℕ} (h : ∀ i ∈ S, Fintype.card (σ i) ≤ q) :
    Fintype.card ((i : S) → σ i) ≤ q ^ S.card := by
  rw [Fintype.card_pi]
  refine (Finset.prod_le_prod (g := fun _ : S => q) (fun i _ => h i i.property)).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]

/-- Regularity is needed only at sites at which the two configurations
can differ. Boundary fields can have arbitrary conditional laws. -/
theorem gap_failure_measure [∀ i, Nonempty (σ i)] {q : ℕ}
    (hW : Influence W S T) (hst : S ⊆ T)
    (hq : ∀ i ∈ T, Fintype.card (σ i) ≤ q)
    (hz : ∀ i ∈ S, ∀ a b, a ≠ b → κ ≤ |z i a - z i b|)
    (hμ : ∀ i ∈ S, ConditionalBound μ i Q) (hκ : 0 < κ) (hδ : 0 ≤ δ) :
    μ {h | ¬ Gap (energy W z h) S δ} ≤
      (q : ℝ≥0∞) ^ (T.card + S.card) * Q (2 * δ / κ) := by
  let L := ((i : T) → σ i) × ((i : S) → σ i)
  let u : L → Config σ := fun p => patch T p.1 (Classical.choice inferInstance)
  let v : L → Config σ := fun p => patch S p.2 (u p)
  let E : L → Set (I → ℝ) := fun p =>
    {h | u p ≠ v p ∧ |energy W z h (u p) - energy W z h (v p)| ≤ δ}
  have hsub : {h | ¬ Gap (energy W z h) S δ} ⊆ ⋃ p, E p := by
    intro h hh
    change ¬ Gap _ _ _ at hh
    unfold Gap at hh
    push Not at hh
    obtain ⟨x, y, hne, hxy, hg⟩ := hh
    let p : L := (fun i => x i, fun i => y i)
    have hxu (i : I) (hi : i ∈ T) : x i = u p i := (patch_eq hi _ _).symm
    have hyv (i : I) (hi : i ∈ T) : y i = v p i := by
      by_cases his : i ∈ S
      · exact (patch_eq his _ _).symm
      · simpa only [v, patch, dite_eq_right his] using (hxy i his).symm.trans (hxu i hi)
    have huv : Outside S (u p) (v p) := patch_outside _ _ _
    refine Set.mem_iUnion.mpr ⟨p, ?_, ?_⟩
    · intro he
      apply hne
      funext i
      by_cases hi : i ∈ S
      · exact (hxu i (hst hi)).trans ((congrFun he i).trans (hyv i (hst hi)).symm)
      · exact hxy i hi
    · rw [← energy_influence hW hst z h _ _ hxy _ _ huv hxu hyv]
      exact hg.le
  have hpair (p : L) : μ (E p) ≤ Q (2 * δ / κ) := by
    by_cases he : u p = v p
    · have hem : E p = ∅ := Set.eq_empty_of_forall_notMem fun _ hh => hh.1 he
      simp [hem]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp he
      have his : i ∈ S := by
        by_contra hn
        exact hi (patch_outside S p.2 (u p) i hn)
      refine (measure_mono ?_).trans (energy_pair_measure (x := u p) (y := v p)
        W (hμ i his) (hz i his _ _ hi) hκ hδ)
      exact fun _ h => h.2
  have hcard : Fintype.card L ≤ q ^ (T.card + S.card) := by
    rw [pow_add, Fintype.card_prod]
    exact Nat.mul_le_mul (word_card hq) (word_card (fun i hi => hq i (hst hi)))
  calc
    _ ≤ μ (⋃ p, E p) := measure_mono hsub
    _ ≤ ∑ p, μ (E p) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : L, Q (2 * δ / κ) := Finset.sum_le_sum fun p _ => hpair p
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_left (by exact_mod_cast hcard) _

end ProductSystem
end Mbl.Memory
