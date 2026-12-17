import Kpz.ThermalPressure.RowUnit

/-!
# Neighbour products including boundary rows of the thermal lattice
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


namespace RowSum

variable {M : ℝ} {C : Cutoff} {i j : RowIndex d}

open scoped ComplexConjugate
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {a b c : Ω → ℂ} {L K : ℝ}

open Finset

def coupled (μ : Measure Ω) (Z : Jet.Test Ω) (a : Ω → ℂ)
    (F : RowIndex d → Ω → ℂ) (S : Finset (RowIndex d)) :=
  entry μ Z (fun w => conj (a w)^2 * ∏ j ∈ S, F j w)

omit [MeasurableSpace Ω] in
/-- Slots at a boundary are filled with the constant phase one. -/
lemma two_slots {F : RowIndex d → Ω → ℂ} {S : Finset (RowIndex d)} {A : (Ω → ℂ) → Prop}
    (hs : S.card ≤ 2) (hf : ∀ j ∈ S, A (F j)) (h2 : S.card < 2 → A 1) :
    ∃ b c, A b ∧ A c ∧ (∀ w, ∏ j ∈ S, F j w = b w*c w) ∧
      ∀ p : (Ω → ℂ) → ℝ, p 1 = 0 → ∑ j ∈ S, p (F j) = p b + p c := by
  rcases hs.eq_or_lt with he|hl
  · obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp he
    refine ⟨F i,F j,hf i (by simp),hf j (by simp),?_,?_⟩
    · intro w; simp [hij]
    · intro p _; simp [hij]
  have ha := h2 hl
  by_cases h : S.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h
    refine ⟨F i,1,hf i (by simp),ha,?_,?_⟩
    · intro w; simp
    · intro p hp; simp [hp]
  have he : S = ∅ := card_eq_zero.mp (by omega)
  subst S
  exact ⟨1,1,ha,ha,fun w => by simp,fun p hp => by simp [hp]⟩

variable {S : Finset (RowIndex d)} {F : RowIndex d → Ω → ℂ}

lemma paired_approx (h : UnitPhase a) (Z : Jet.Test Ω)
    (hs : S.card ≤ 2) (hf : ∀ j ∈ S, UnitPhase (F j))
    (hg : ∀ j ∈ S, SquareBound μ (fun w => F j w - a w) K)
    (h₂ : S.card < 2 → SquareBound μ (fun w => 1 - a w) K) :
    |coupled μ Z a F S -
      ((∑ j ∈ S, entry μ Z (F j))-2*entry μ Z a+(∑ j ∈ S, wedge μ Z a (F j)))| ≤ K^2 := by
  let A (b : Ω → ℂ) := UnitPhase b ∧ SquareBound μ (fun w => b w - a w) K
  obtain ⟨b,c,⟨hb,hb'⟩,⟨hc,hc'⟩,hp,hh⟩ := two_slots (F:=F) (A:=A) hs
    (fun j hj => ⟨hf j hj,hg j hj⟩) (fun hu => ⟨UnitPhase.one,h₂ hu⟩)
  unfold coupled
  simp_rw [hp]
  rw [hh _ (entry_one μ Z),hh _ (wedge_one μ Z a)]
  unfold wedge
  convert h.pair_bound hb hc Z hb' hc' using 1
  · congr 2;ring
  · ring

lemma unpaired_approx (h : UnitPhase a) (Z : Jet.Test Ω)
    (hs : S.card ≤ 2) (hf : ∀ j ∈ S, UnitPhase (F j))
    (ha : SquareBound μ (fun w => 1-a w) L)
    (hg : ∀ j ∈ S, SquareBound μ (fun w => F j w - a w) K)
    (h₂ : S.card < 2 → SquareBound μ (fun w => 1 - a w) K) :
    |coupled μ Z a F S - ((∑ j ∈ S, entry μ Z (F j))-2*entry μ Z a)| ≤ K^2 + 2*(L*K) := by
  have hh := paired_approx h Z hs hf hg h₂
  have hm : |∑ j ∈ S, wedge μ Z a (F j)| ≤ 2*(L*K) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hK : 0 ≤ K := by
      rcases S.eq_empty_or_nonempty with he | ⟨j,hj⟩
      · exact (h₂ (by simp [he])).nonneg
      exact (hg j hj).nonneg
    refine (sum_le_sum (fun j hj => h.wedge_bound (hf j hj) Z ha (hg j hj))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (mul_nonneg ha.nonneg hK)
  have he := (abs_add_le _ _).trans (add_le_add hh hm)
  rw [sub_add_eq_sub_sub,sub_add_cancel] at he
  exact he

end RowSum

end Kpz.ThermalPressure
