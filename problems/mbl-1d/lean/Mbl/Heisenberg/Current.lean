module

public import Mbl.Heisenberg.Interval

/-!
# Support of the current across a corrected cut
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.Memory.Ising Mbl.LateTime
open scoped Matrix.Norms.L2Operator

variable {Λ S : Finset ℤ} {x y i : ℤ} {l : ℕ} {D : Op Λ}

lemma number_supported (Λ : Finset ℤ) (i : ℤ) : Supported {i} (number Λ i) := by
  unfold number
  split
  · exact ((Supported.one _).add (Z_supported Λ i)).smul _
  · exact Supported.zero _

lemma left_supported (Λ : Finset ℤ) (x : ℤ) :
    Supported (Λ.filter fun i => i ≤ x) (left Λ x) := by
  rw [left_eq_sum]
  exact Supported.sum _ fun i hi => (number_supported Λ i).mono (singleton_subset_iff.mpr hi)

lemma left_sub_supported (Λ : Finset ℤ) (h : x ≤ y) :
    Supported (Finset.Ioc x y) (left Λ y - left Λ x) := by
  rw [left_sub_eq_sum h]
  exact Supported.sum _ fun i hi => (number_supported Λ i).mono (singleton_subset_iff.mpr hi)

lemma left_commute_supported (hs : Supported S D) (h : ∀ i ∈ S, x < i) :
    Commute (left Λ x) D := by
  exact (left_supported Λ x).commute hs (disjoint_left.mpr fun i hi hi' =>
    (h i hi').not_ge (mem_filter.mp hi).2)

lemma left_step (Λ : Finset ℤ) (x : ℤ) :
    left Λ x - left Λ (x - 1) = number Λ x := by
  rw [left_sub_eq_sum (show x - 1 ≤ x by omega)]
  have he : Finset.Ioc (x - 1) x = {x} := by
    ext i
    simp only [mem_Ioc, mem_singleton]
    omega
  rw [he, sum_singleton]

/-- The current through x has support on a single bond. -/
theorem left_current (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (x : ℤ) :
    H Λ W ω * left Λ x - left Λ x * H Λ W ω =
      exchange Λ x * number Λ x - number Λ x * exchange Λ x := by
  rw [commutator_left, ← left_step, mul_sub, sub_mul,
    (exchange_commute_left Λ (show x ≠ x - 1 by omega)).eq]
  abel

lemma commutator_supported (hs : Supported (Finset.Ioc x y) D) (W : ℝ) (ω : ℤ → ℝ) :
    Supported (Finset.Icc x (y+1)) (H Λ W ω * D - D * H Λ W ω) := by
  rw [H, Finset.sum_mul, Finset.mul_sum, ← sum_sub_distrib]
  apply Supported.sum
  intro i _
  have ht : Supported {i,i+1} (exchange Λ i + ((W * ω i / 2 : ℝ) : ℂ) • Z Λ i) :=
    (exchange_supported Λ i).add (((Z_supported Λ i).mono (by simp)).smul _)
  by_cases hi : x ≤ i ∧ i ≤ y
  · have h1 := ht.mono (T := Finset.Icc x (y+1)) (by
      intro k hk
      simp only [mem_insert, mem_singleton, mem_Icc] at hk ⊢
      omega)
    have h2 := hs.mono (T := Finset.Icc x (y+1)) (by
      intro k hk
      simp only [mem_Ioc, mem_Icc] at hk ⊢
      omega)
    exact (h1.mul h2).sub (h2.mul h1)
  · have hc := ht.commute hs (by
      apply disjoint_left.mpr
      intro k hk hk'
      simp only [mem_insert, mem_singleton, mem_Ioc] at hk hk'
      omega)
    rw [hc.eq, sub_self]
    exact Supported.zero _

theorem corrected_support (hs : Supported (Finset.Ioc x (x+l)) D) (W : ℝ) (ω : ℤ → ℝ) :
    Supported (Finset.Icc x (x+l+1))
      (H Λ W ω * (left Λ x + D) - (left Λ x + D) * H Λ W ω) := by
  have h1 := (exchange_supported Λ x).mono (T := Finset.Icc x (x+l+1)) (by
    intro k hk
    simp only [mem_insert, mem_singleton, mem_Icc] at hk ⊢
    omega)
  have h2 := (number_supported Λ x).mono (T := Finset.Icc x (x+l+1)) (by simp; omega)
  rw [mul_add, add_mul, add_sub_add_comm, left_current]
  exact ((h1.mul h2).sub (h2.mul h1)).add (commutator_supported hs W ω)


lemma Insulating.mono {W ε δ : ℝ} {ω : ℤ → ℝ} (h : Insulating Λ W ω x l ε) (he : ε ≤ δ) :
    Insulating Λ W ω x l δ := by
  obtain ⟨D, hd, hs, hb, hc⟩ := h
  exact ⟨D, hd, hs, hb, hc.trans he⟩

lemma insulating_end (W : ℝ) (ω : ℤ → ℝ) (hx : x+1 ∉ Λ) {ε : ℝ} (hε : 0 ≤ ε) :
    Insulating Λ W ω x 0 ε := by
  refine ⟨0, IsSelfAdjoint.zero _, Supported.zero _, by simp, ?_⟩
  rw [add_zero, (left_commute_H_of_end _ W ω hx).eq, sub_self, norm_zero]
  exact hε

/-- From a successful search to the right of a cut, record its reach
and the current bound including the cost of exponential weighting. -/
def NearCut (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (x : ℤ) (R ε : ℝ) : Prop :=
  ∃ y : ℤ, ∃ l : ℕ, x ≤ y ∧ (y : ℝ) + l - x ≤ R ∧
    Insulating Λ W ω y l (ε * Real.exp (-(l : ℝ)))

theorem nearCut_of_interval {W R ε : ℝ} {ω : ℤ → ℝ} {a b : ℤ}
    (hy : x ≤ y) (hr : (y : ℝ) + l - x ≤ R) (hε : 0 ≤ ε)
    (hx : x ∈ Finset.Icc a b)
    (h : Finset.Ioc y (y+l) ⊆ Finset.Icc a b →
      Insulating (Finset.Icc a b) W ω y l (ε * Real.exp (-(l : ℝ)))) :
    NearCut (Finset.Icc a b) W ω x R ε := by
  obtain ⟨ha, hb⟩ := mem_Icc.mp hx
  by_cases he : y + l ≤ b
  · exact ⟨y, l, hy, hr, h fun i hi => mem_Icc.mpr
      ⟨(ha.trans hy).trans (mem_Ioc.mp hi).1.le, (mem_Ioc.mp hi).2.trans he⟩⟩
  · refine ⟨b, 0, hb, ?_, insulating_end W ω (by simp) (by positivity)⟩
    have hh : (b : ℝ) ≤ y + (l : ℝ) := by exact_mod_cast (le_of_not_ge he)
    push_cast
    linarith

end Mbl.Heisenberg
