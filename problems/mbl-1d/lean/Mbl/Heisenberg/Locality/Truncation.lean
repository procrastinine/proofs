module

public import Mbl.Heisenberg.Locality.Hamiltonian
public import Mbl.Heisenberg.Locality.Duhamel

/-!
# Finite propagation speed for the random-field Heisenberg chain

Truncate the evolution of an observable to a neighborhood of its support.
In the Duhamel comparison only the two bonds crossing the boundary can
contribute. They commute with the observable evolved in a neighborhood
one site smaller. Iteration therefore gives a geometric gain for each
extra site retained, uniformly in every longitudinal field.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.LateTime
open scoped Matrix.Norms.L2Operator

namespace Locality

variable {Λ Γ S : Finset ℤ} {a b : ℤ} {n : ℕ}

/-- Enlarge an interval by `n` sites on each side. -/
def window (a b : ℤ) (n : ℕ) : Finset ℤ := Icc (a - n) (b + n)

@[simp] theorem mem_window {i : ℤ} :
    i ∈ window a b n ↔ a - n ≤ i ∧ i ≤ b + n := mem_Icc

theorem subset_window (a b : ℤ) (n : ℕ) : Icc a b ⊆ window a b n := by
  intro i hi
  rw [mem_window]
  rw [mem_Icc] at hi
  omega

theorem crossing_subset (Γ : Finset ℤ) (a b : ℤ) (n : ℕ) :
    crossing (Γ ∩ window a b n) Γ ⊆ {a - n - 1, b + n} := by
  intro i hi
  obtain ⟨h₁,h₂,h₃⟩ := mem_crossing.mp hi
  simp only [mem_insert, mem_singleton]
  simp only [mem_inter, h₁, h₂, true_and, mem_window] at h₃
  omega

theorem norm_contact (Γ : Finset ℤ) (a b : ℤ) (n : ℕ) :
    ‖contact (Γ ∩ window a b n) Γ‖ ≤ 2 := by
  refine (contact_norm_le _ _).trans ?_
  have h := card_le_card (crossing_subset Γ a b n)
  have h' : ({a - n - 1, b + n} : Finset ℤ).card ≤ 2 := by
    simpa using card_insert_le (a - n - 1) ({b + n} : Finset ℤ)
  exact_mod_cast h.trans h'

theorem contact_commute {X : Op Γ} (hx : Supported (window a b n) X) :
    Commute (contact (Γ ∩ window a b (n+1)) Γ) X := by
  unfold contact
  refine Commute.sum_left _ _ _ ?_
  intro i hi
  have h := crossing_subset Γ a b (n+1) hi
  refine (exchange_supported _ _).commute hx ?_
  rw [mem_insert, mem_singleton] at h
  refine disjoint_left.mpr fun j hj hj' => ?_
  rw [mem_insert, mem_singleton] at hj
  rw [mem_window] at hj'
  omega

/-- If the decoupled exterior commutes with `X` and the boundary
interaction commutes with `Y`, only the error `X-Y` enters. -/
private theorem boundary_commutator (h : Λ ⊆ Γ) (W : ℝ) (ω : ℤ → ℝ)
    {X Y : Op Γ} (hx : Supported Λ X) (hy : Commute (contact Λ Γ) Y) :
    ‖(embed h (H Λ W ω) - H Γ W ω) * X - X * (embed h (H Λ W ω) - H Γ W ω)‖ ≤
      2 * ‖contact Λ Γ‖ * ‖X-Y‖ := by
  let B := embed (show Γ \ Λ ⊆ Γ from sdiff_subset) (H (Γ \ Λ) W ω)
  have hb : Commute B X := (embed_supported _ _).commute hx sdiff_disjoint
  have e : embed h (H Λ W ω) - H Γ W ω = -(B + contact Λ Γ) := by
    rw [H_split h]
    unfold B
    abel
  rw [e, neg_mul, mul_neg, neg_sub_neg, norm_sub_rev, add_mul, mul_add, hb.eq,
    add_sub_add_left_eq_sub]
  have hh : contact Λ Γ * X - X * contact Λ Γ =
      contact Λ Γ * (X-Y) - (X-Y) * contact Λ Γ := by
    rw [mul_sub, sub_mul, hy.eq, sub_sub_sub_cancel_right]
  rw [hh]
  exact commutator_le _ _

/-- Comparing a finite chain to its restriction costs an exponentially
small error in the width of the surrounding collar. The center may be
an arbitrary finite support contained in the specified interval. -/
theorem truncate_orbit (hs : S ⊆ Icc a b) (W : ℝ) (ω : ℤ → ℝ) (X : Op S)
    (n : ℕ) {Λ Γ : Finset ℤ} (h : S ⊆ Λ) (k : Λ ⊆ Γ)
    (hΛ : Λ = Γ ∩ window a b n) (t : ℝ) :
    ‖orbit (H Γ W ω) (embed (h.trans k) X) t -
      embed k (orbit (H Λ W ω) (embed h X) t)‖ ≤
      (2 * ‖X‖ * (1/2 : ℝ)^n) * Real.exp (8 * |t|) := by
  induction n generalizing Λ Γ t with
  | zero =>
    refine (norm_sub_le _ _).trans ?_
    rw [orbit_norm (H_selfAdjoint _ _ _), pow_zero, mul_one]
    have h₁ := norm_embed_le (h.trans k) X
    have h₂ := norm_embed_le k (orbit (H Λ W ω) (embed h X) t)
    rw [orbit_norm (H_selfAdjoint _ _ _)] at h₂
    refine (add_le_add h₁ (h₂.trans (norm_embed_le h X))).trans ?_
    rw [← two_mul]
    exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp_iff.mpr (by positivity))
  | succ n ih =>
    rw [embed_orbit, embed_trans]
    refine compare_orbit (H_selfAdjoint _ _ _) ((H_selfAdjoint _ _ _).map _)
      _ (by positivity) ?_ t
    intro u
    let Δ := Λ ∩ window a b n
    have hΔ : S ⊆ Δ := subset_inter h (hs.trans (subset_window _ _ _))
    have kΔ : Δ ⊆ Λ := inter_subset_left
    let Y := orbit (H Δ W ω) (embed hΔ X) u
    have hy : Commute (contact Λ Γ) (embed (kΔ.trans k) Y) := by
      rw [congrArg (fun L => contact L Γ) hΛ]
      exact contact_commute ((embed_supported _ _).mono inter_subset_right)
    rw [← embed_trans h k, ← embed_orbit]
    refine (boundary_commutator k W ω (embed_supported _ _) hy).trans ?_
    have hc : ‖contact Λ Γ‖ ≤ 2 := hΛ.symm ▸ norm_contact Γ a b (n+1)
    have hp : ‖embed k (orbit (H Λ W ω) (embed h X) u) - embed (kΔ.trans k) Y‖ ≤
        (2 * ‖X‖ * (1/2 : ℝ)^n) * Real.exp (8 * |u|) := by
      rw [← embed_trans kΔ k, ← map_sub]
      exact (norm_embed_le k _).trans (ih hΔ kΔ rfl u)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num)) hp
      (norm_nonneg _) (by norm_num)).trans_eq ?_
    rw [pow_succ]
    ring

end Locality

end Mbl.Heisenberg
