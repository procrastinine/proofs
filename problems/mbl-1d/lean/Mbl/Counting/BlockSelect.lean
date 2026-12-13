module

public import Mbl.Counting.BlockCuts

/-!
# Choosing one block and one angle

Only the finite sum of connected memories is needed to choose a pair
of cuts and an observable. The choice is made after taking averages
over the measurements and can also be made after the volume limit.
-/

@[expose] public section

noncomputable section

namespace Mbl.Counting

open Finset MeasureTheory
open scoped BigOperators

namespace Block

variable {m q d : ℕ} {a b ε : ℝ} {M : Fin m → Fin m → (ℝ → ℝ) → ℝ}

/-- Turn the affine lower bound in the single-cut probabilities into
a positive lower bound for the sum of the connected terms. -/
theorem positive_sum (hm : 2 ≤ m*ε) (hb : m*ε ≤ b) (hq : 8 ≤ q*ε^2)
    (hl : (3/4 : ℝ)*q^2 * ((2*(m*ε)-1)*b - (m*ε)^2) - (m : ℝ)^2 * (2*q) ≤
      sumMemory a q M) :
    (m : ℝ)^2 * ((q : ℝ)^2 * (ε^2/8)) ≤ sumMemory a q M := by
  refine le_trans ?_ hl
  have h₁ := mul_le_mul_of_nonneg_left (many_pairs hm hb)
    (by positivity : (0 : ℝ) ≤ 3/4*q^2)
  have h₂ := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ (m : ℝ)^2*q)
  linarith

private theorem select_two {I : Type*} {s : Finset I} {f : I → I → ℝ}
    (hs : s.Nonempty) (c : ℝ)
    (h : (s.card : ℝ)^2 * c ≤ ∑ i ∈ s, ∑ j ∈ s, f i j) :
    ∃ i ∈ s, ∃ j ∈ s, c ≤ f i j := by
  have hc : ∑ _i ∈ s, ∑ _j ∈ s, c = (s.card : ℝ)^2*c := by
    rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul]
    ring
  obtain ⟨i,hi,ht⟩ := exists_le_of_sum_le hs (hc.trans_le h)
  exact ⟨i,hi,exists_le_of_sum_le hs ht⟩

/-- The diagonal pairs have zero contribution, so a positive average
yields a genuine block, and at least one of sine and cosine retains
half the sum on that block. -/
theorem choose_pair (hε : 0 < ε) (hm : 0 < m) (hq : 0 < q) (ha : 0 ≤ a)
    (hl : (m : ℝ)^2 * ((q : ℝ)^2 * (ε^2/8)) ≤ sumMemory a q M) :
    ∃ i j : Fin m, i ≠ j ∧ ∃ θ : ℝ, |θ| ≤ a ∧
      ε^2/16 ≤ max (M i j (fun x => Real.cos (θ*x))) (M i j (fun x => Real.sin (θ*x))) := by
  have hu : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,mem_univ _⟩
  have hn : (range q).Nonempty := nonempty_range_iff.mpr hq.ne'
  unfold sumMemory at hl
  conv_lhs at hl => rw [← Fintype.card_fin m,← card_univ]
  obtain ⟨i,_,j,_,hp⟩ := select_two hu _ hl
  split at hp
  next he => exact absurd hp (not_le.mpr (by positivity))
  next he =>
    conv_lhs at hp => rw [← card_range q]
    obtain ⟨u,hu,v,hv,ht⟩ := select_two hn _ hp
    refine ⟨i,j,he,angle a q u v,angle_bound ha hu hv,?_⟩
    unfold trig at ht
    let C := M i j (fun x => Real.cos (angle a q u v*x))
    let S := M i j (fun x => Real.sin (angle a q u v*x))
    change ε^2/16 ≤ max C S
    change ε^2/8 ≤ C + S at ht
    linarith [le_max_left C S,le_max_right C S]

end Block

end Mbl.Counting
