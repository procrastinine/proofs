module

public import Quench.Thermal.Towers.Oriented

/-!
# Controlling transitions across the other level

In the antisymmetric test only one of the two transitions requires
a correction. A transition across the smaller level is bounded by a
moment of lower order. This estimate will be summable even when the
two levels are on very different scales.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

namespace Offsets

variable {o : Offsets} {b e s t L : ℝ}

def cost (o : Offsets) (b e s t L : ℝ) (j : ℕ) :=
  2 * o.clip s t L j * o.v e j / o.v b j

namespace Step

variable (h : o.Step b e s t)

include h

theorem cost_pos (hL : 0 < L) (j : ℕ) : 0 < o.cost b e s t L j :=
  div_pos (mul_pos (mul_pos (by norm_num) (h.positive hL _))
    (o.v_pos (o.strip_pos h.eps) _)) (o.v_pos h.strip _)

theorem forward (hL : 0 < L) (k j : ℕ) :
    o.clip s t L k * o.v e j - o.v b k * o.cost b e s t L j ≤ o.orient s t e L k j := by
  rcases lt_or_ge j k with hj|hj
  · rw [orient,directed,ite_eq_left hj]
    exact sub_le_self _ (mul_pos (o.v_pos h.strip _) (h.cost_pos hL _)).le
  have he := o.v_pos (o.strip_pos h.eps) j
  have hm : 2 * (o.clip s t L k * o.v e j) ≤ o.v b k * o.cost b e s t L j := by
    rw [cost,← mul_div_assoc,le_div_iff₀ (o.v_pos h.strip j)]
    linarith only [mul_le_mul_of_nonneg_right (h.clip_base hL hj) he.le]
  have hu : |o.orient s t e L k j| ≤ o.clip s t L k * o.v e j :=
    directed_abs (h.positive hL) (o.v_pos (o.strip_pos h.eps)) (h.clip_cross hL) k j
  linarith only [hm,(abs_le.mp hu).1]

theorem backward (hL : 0 < L) (i k : ℕ) :
    -(o.v e k * o.clip s t L i) ≤ o.orient s t e L k i := by
  rw [orient,directed_anti,neg_le_neg_iff,mul_comm]
  exact directed_le (h.positive hL) (o.v_pos (o.strip_pos h.eps)) i k

theorem first (hL : 0 < L) (i j : ℕ) :
    act o.Q (o.clip s t L) i * o.v e j - o.q b i * o.v b i * o.cost b e s t L j ≤
      left o.Q (o.orient s t e L) i j := by
  refine hasSum_le (fun k => ?_) (((h.clip_sum hL i).hasSum.mul_right (o.v e j)).sub
    ((o.Q_hasSum h.strip i).mul_right (o.cost b e s t L j))) (h.orient_sum hL i j).hasSum
  rw [mul_assoc,mul_assoc,← mul_sub]
  exact mul_le_mul_of_nonneg_left (h.forward hL k j) (o.Q_pos _ _).le

theorem second (hL : 0 < L) (i j : ℕ) :
    -(o.q e j * o.v e j * o.clip s t L i) ≤ left o.Q (o.orient s t e L) j i := by
  refine hasSum_le (fun k => ?_) (((o.Q_hasSum (o.strip_pos h.eps) j).mul_right
    (o.clip s t L i)).neg) (h.orient_sum hL j i).hasSum
  rw [mul_assoc,← mul_neg]
  exact mul_le_mul_of_nonneg_left (h.backward hL i k) (o.Q_pos _ _).le

theorem difference (hL : 0 < L) (i j : ℕ) :
    (o.q s i - (1-o.Λ e)/4 - o.Λ e) * (o.clip s t L i * o.v e j) -
      o.Λ b * o.v b i * o.cost b e s t L j ≤ diff o.Q (o.orient s t e L) i j := by
  have hv := o.v_pos (o.strip_pos h.eps) j
  have ht := (h.positive hL i).le
  have h1 := mul_le_mul_of_nonneg_right (h.clip_lower hL i) hv.le
  have h2 := mul_le_mul_of_nonneg_right (h.fee_le i) (mul_nonneg ht hv.le)
  have h3 := mul_le_mul_of_nonneg_right
    (o.q_lt (o.strip_pos h.eps) (h.eps.2.trans o.γ_lt_p) j).le (mul_nonneg ht hv.le)
  have h4 := mul_le_mul_of_nonneg_right
    (o.q_lt h.strip (h.base.trans_le (h.small.trans o.p_pos.le)) i).le
    (mul_pos (o.v_pos h.strip i) (h.cost_pos hL j)).le
  unfold diff
  linarith only [h1,h2,h3,h4,h.first hL i j,h.second hL i j]

theorem shortfall :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L, 0 < L → ∀ i,
      (1-(1-o.Λ e)/4-o.q s i) * o.clip s t L i ≤ C * o.v b i := by
  let f (i : ℕ) := max 0 (1-(1-o.Λ e)/4-o.q s i)
  have hh : 1-(1-o.Λ e)/4 < o.Λ s := by linarith [o.Λ_lt h.eps,o.Λ_lower h.start h.small]
  have ht : (fun i => f i * o.v t i / o.v b i) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [(o.q_limit h.start).eventually (le_mem_nhds hh)] with i hi
    rw [show f i = 0 from max_eq_left (sub_nonpos.mpr hi),zero_mul,zero_div]
  obtain ⟨C,hC⟩ := ht.tendsto.bddAbove_range
  refine ⟨max 0 C,le_max_left _ _,fun L hL i => ?_⟩
  have hu : f i * o.v t i / o.v b i ≤ C := hC (mem_range_self i)
  refine (mul_le_mul (le_max_right _ _) (min_le_left _ _) (h.positive hL i).le
    (le_max_left _ _)).trans ?_
  exact (div_le_iff₀ (o.v_pos h.strip i)).mp (hu.trans (le_max_right _ _))

end Step
end Offsets

end Quench.Tower
end
