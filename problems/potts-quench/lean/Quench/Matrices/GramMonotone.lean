module

public import Quench.Matrices.GramWindow

/-!
# Monotonicity up to half of the time period

Pairing the two orders in a spectral sum shows that a correlation
of the same real observable at two times decreases as the times move
apart up to half the period. In particular it is bounded by every
block average taken on a shorter time interval.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Heat.Gram

variable {X : Type*} [Fintype X] [DecidableEq X] {A : Matrix X X ℝ}
  {m t s j u : ℕ}

theorem two_powers {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : u ≤ t) (ht : t ≤ s) :
    x^s * y^t + x^t * y^s ≤ x^(s+(t-u)) * y^u + x^u * y^(s+(t-u)) := by
  let r := t-u
  let p := s-u
  have he : 0 ≤ (x^r-y^r) * (x^p-y^p) := by
    rcases le_total x y with hxy|hxy
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (pow_le_pow_left₀ hx hxy _))
        (sub_nonpos.mpr (pow_le_pow_left₀ hx hxy _))
    exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy hxy _))
      (sub_nonneg.mpr (pow_le_pow_left₀ hy hxy _))
  rw [← sub_nonneg]
  refine le_trans (mul_nonneg (mul_nonneg (pow_nonneg hx u) (pow_nonneg hy u)) he) ?_
  change _ ≤ x^(s+r) * y^u + x^u * y^(s+r) - (x^s * y^t + x^t * y^s)
  have h₁ : s = p+u := by unfold p; omega
  have h₂ : t = r+u := by unfold r; omega
  rw [h₁,h₂]
  simp only [pow_add]
  exact le_of_eq (by ring)

variable (g : Gram A)
include g

theorem time_mono (f : X → ℝ) (h : u ≤ t) (ht : t ≤ s) :
    spinWord A f f t s ≤ spinWord A f f u (s+(t-u)) := by
  have hc (a b : ℕ) : 2 * spinWord A f f a b =
      ∑ i, ∑ j, (g.root i^b * g.root j^a + g.root i^a * g.root j^b) *
        (g.entry f i j * g.entry f i j) := by
    rw [two_mul,spinWord_swap A f f a b]
    conv_lhs => rhs; rw [spinWord_swap]
    simp only [g.expand,piece,add_mul,sum_add_distrib]
    exact add_comm _ _
  rw [← mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2),hc,hc]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_right (two_powers (g.root_nonneg i) (g.root_nonneg j) h ht)
    (mul_self_nonneg _)

theorem time_block (f : X → ℝ) [NeZero j] (h : j ≤ t+1) (ht : t ≤ s) :
    spinWord A f f t s ≤ block A f j (t+s) := by
  rw [block,window]
  conv_lhs => rw [← intervalMean_const (j := j) (spinWord A f f t s)]
  refine intervalMean_mono fun a => ?_
  conv_lhs => rw [← intervalMean_const (j := j) (spinWord A f f t s)]
  refine intervalMean_mono fun b => ?_
  have hd := distance_lt a b
  rw [show t+s-distance a b = s+(t-distance a b) by omega]
  exact g.time_mono f (by omega) ht

end Quench.Heat.Gram
