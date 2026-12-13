module

public import Quench.Potts.Rectangles.BulkPartition

/-!
# The full finite-temperature trace with no parity restriction
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n m : ℕ} {l : ℝ}
  {P : Bulk l} (D : Calibrated C P) (Ω : Vacuum (finRotate n) C) {z : ℂ}

variable {a b t u : ℝ}

open Spatial

/-- The number of thermally accessible states is bounded at each positive
aspect ratio, with energy measured from the true ground state of the ring. -/
def BoundedHeat (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] (l : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ U : ℝ, 0 < U ∧
    ∀ n : ℕ, ∀ t : ℝ, a*n ≤ t → heatSize C l n t ≤ U

theorem heatSize_zero (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C]
    (l : ℝ) (n : ℕ) : heatSize C l n 0 = q C ^ n := by
  simp [heatSize,heat_zero,q]

theorem heatSize_mono (hl : 0 ≤ l) (hl' : l < π/2) (n : ℕ) (h : u ≤ t) :
    heatSize C l n t ≤ heatSize C l n u :=
  RowSpectrum.heat_mono (ringVacuum C n) hl hl' h

namespace TorusBound

variable (H : TorusBound C P)
include D H

theorem even_partition (ha : 0 < a) (b : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 0 < n → Even n →
      ∀ t : ℝ, a*n ≤ t → t ≤ b*n → ring C (bulkEnergy C) (t/velocity l) n ≤ B := by
  obtain ⟨U,hu,h⟩ := H.heat_even D ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hq : 1 ≤ q C := Inversion.one_le_q
  refine ⟨exp (b*penalty C) * max U (q C^N),mul_pos (exp_pos _) (lt_max_of_lt_left hu),?_⟩
  intro n hn he t ht ht'
  have hp : 0 ≤ t := (by positivity : 0 ≤ a*n).trans ht
  refine (D.partition_le hn hp ht').trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  rcases le_total N n with h'|h'
  · exact le_max_of_le_left (hN n h' he t ht)
  refine le_max_of_le_right ((heatSize_mono D.ang D.acute n hp).trans ?_)
  rw [heatSize_zero]
  exact pow_le_pow_right₀ hq h'

theorem bounded_heat : BoundedHeat C l := by
  intro a ha
  obtain ⟨B,hb,h⟩ := H.even_partition D (half_pos ha) (2*a)
  have hq : 1 ≤ q C := Inversion.one_le_q
  refine ⟨max B (q C),lt_max_of_lt_left hb,?_⟩
  intro n t ht
  have hp : 0 ≤ a*n := by positivity
  refine (heatSize_mono D.ang D.acute n ht).trans ?_
  by_cases hn : n ≤ 1
  · refine le_max_of_le_right ((heatSize_mono D.ang D.acute n hp).trans ?_)
    rw [heatSize_zero]
    simpa using (pow_le_pow_right₀ hq hn)
  have hn' : 0 < n := by omega
  refine le_max_of_le_left ((D.heatSize_le hn' hp).trans ?_)
  by_cases he : Even n
  · exact h n hn' he _ (by nlinarith) (by nlinarith)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn'.ne'
  have he₀ := Nat.not_even_iff_odd.mp he
  have h₀ : Even m := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp he₀)
  have h₂ : Even (m+2) := h₀.add (by decide)
  have hm : 0 < m := by omega
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hu := mul_le_mul_of_nonneg_left hm' ha.le
  have e₁ := h m hm h₀ (a * (m+1:ℕ)) (by push_cast;linarith) (by push_cast;linarith)
  have e₂ := h (m+2) (by omega) h₂ (a * (m+1:ℕ)) (by push_cast;linarith) (by push_cast;linarith)
  have hβ := div_nonneg hp (velocity_pos D.ang D.acute).le
  have hh := (ring_log_convex C (bulkEnergy C) hβ hm).trans
    (mul_le_mul e₁ e₂ (ring_pos C _ _ _).le hb.le)
  exact le_of_sq_le_sq (by rwa [sq B]) hb.le

end TorusBound

include D in
theorem Calibrated.bounded_heat {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (h : Separated C P d) :
    BoundedHeat C l := by
  obtain ⟨H⟩ := D.torus hd hd' h
  exact H.bounded_heat D

end Quench.Potts
end
