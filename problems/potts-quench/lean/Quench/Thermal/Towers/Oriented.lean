module

public import Quench.Thermal.Towers.Clip

/-!
# An antisymmetric test on the two levels

Give the larger level the clipped weight and the smaller one a
positive moment. This chooses the smaller of the two products.
Consequently either coordinate can be summed absolutely using only
the old moment order.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

def ordered (f g : ℕ → ℝ) (i j : ℕ) := f (max i j) * g (min i j)

def directed (f g : ℕ → ℝ) (i j : ℕ) :=
  if j < i then f i * g j else if i < j then -(f j * g i) else 0

theorem ordered_symm (f g : ℕ → ℝ) (i j : ℕ) : ordered f g i j = ordered f g j i := by
  rw [ordered,ordered,max_comm,min_comm]

theorem ordered_eq (f g : ℕ → ℝ) {i j : ℕ} (h : j ≤ i) :
    ordered f g i j = f i * g j := by rw [ordered,max_eq_left h,min_eq_right h]

theorem directed_anti (f g : ℕ → ℝ) : Anti (directed f g) := by
  intro i j
  unfold directed
  split_ifs <;> first | omega | ring

theorem directed_le {f g : ℕ → ℝ} (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i) (i j : ℕ) :
    directed f g i j ≤ f i * g j := by
  unfold directed
  split_ifs
  · exact le_rfl
  · exact (neg_nonpos.mpr (mul_pos (hf j) (hg i)).le).trans (mul_pos (hf i) (hg j)).le
  exact (mul_pos (hf i) (hg j)).le

theorem directed_abs {f g : ℕ → ℝ} (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i)
    (hc : ∀ {j i : ℕ}, j ≤ i → f i * g j ≤ f j * g i) (i j : ℕ) :
    |directed f g i j| ≤ f i * g j := by
  unfold directed
  split_ifs with h k
  · exact (abs_of_pos (mul_pos (hf i) (hg j))).le
  · rw [abs_neg,abs_of_pos (mul_pos (hf j) (hg i))]
    exact hc k.le
  rw [abs_zero]
  exact (mul_pos (hf i) (hg j)).le

namespace Offsets

def orient (o : Offsets) (s t e L : ℝ) := directed (o.clip s t L) (o.v e)
def rect (o : Offsets) (s e : ℝ) := ordered (o.v s) (o.v e)

namespace Step

variable {o : Offsets} {b e s t L : ℝ} {μ : Matrix} (h : o.Step b e s t)

include h

theorem orient_left (hL : 0 < L) (i j : ℕ) :
    |o.orient s t e L i j| ≤ o.v s i * (L * o.v e j) := by
  refine (directed_abs (h.positive hL) (o.v_pos (o.strip_pos h.eps)) (h.clip_cross hL) i j).trans ?_
  rw [mul_left_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (min_le_right _ _) (o.v_pos (o.strip_pos h.eps) _).le

theorem orient_right (hL : 0 < L) (i j : ℕ) :
    |o.orient s t e L i j| ≤ o.v e i * (L * o.v s j) := by
  rw [orient,directed_anti,abs_neg,mul_left_comm,mul_comm (o.v e i),← mul_left_comm]
  exact h.orient_left hL j i

theorem orient_abs (hL : 0 < L) (i j : ℕ) :
    Summable (fun k => o.Q k i * |o.orient s t e L k j|) := by
  refine ((o.Q_hasSum h.start i).summable.mul_right (L*o.v e j)).of_norm_bounded fun k => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_abs,abs_of_pos (o.Q_pos _ _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.orient_left hL k j) (o.Q_pos _ _).le

theorem orient_sum (hL : 0 < L) (i j : ℕ) :
    Summable (fun k => o.Q k i * o.orient s t e L k j) := by
  refine (h.orient_abs hL i j).of_norm_bounded fun k => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (o.Q_pos _ _)]

theorem orient_bound (hL : 0 < L) (i j : ℕ) :
    left o.Q (fun k n => |o.orient s t e L k n|) i j ≤
      (max (o.Λ s) (o.Λ e) * L) * o.rect s e i j := by
  have he := o.strip_pos h.eps
  have hs := o.q_lt h.start (h.small.trans_lt o.p_pos) i
  have hu := o.q_lt he (h.eps.2.trans o.γ_lt_p) i
  have hh := h.orient_abs hL i j
  rcases le_total j i with hj|hj
  · refine (hasSum_le (fun k => ?_) hh.hasSum
      ((o.Q_hasSum h.start i).mul_right (L * o.v e j))).trans ?_
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.orient_left hL k j) (o.Q_pos _ _).le
    rw [rect,ordered_eq _ _ hj]
    nlinarith only [mul_le_mul_of_nonneg_right
      (hs.le.trans (le_max_left _ (o.Λ e)))
      (mul_pos hL (mul_pos (o.v_pos h.start i) (o.v_pos he j))).le]
  refine (hasSum_le (fun k => ?_) hh.hasSum
    ((o.Q_hasSum he i).mul_right (L * o.v s j))).trans ?_
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.orient_right hL k j) (o.Q_pos _ _).le
  rw [rect,ordered_symm,ordered_eq _ _ hj]
  nlinarith only [mul_le_mul_of_nonneg_right (hu.le.trans (le_max_right (o.Λ s) _))
    (mul_pos hL (mul_pos (o.v_pos he i) (o.v_pos h.start j))).le]

theorem admissible (hL : 0 < L) (hμ : Positive μ) (hm : FiniteTest μ (o.rect s e)) :
    Admissible o.Q μ (o.orient s t e L) := by
  refine ⟨h.orient_sum hL,hμ.mono (hm.const_mul (max (o.Λ s) (o.Λ e) * L))
    (fun i j => ?_) (h.orient_bound hL)⟩
  exact tsum_nonneg fun _ => mul_nonneg (o.Q_pos _ _).le (abs_nonneg _)

end Step
end Offsets

end Quench.Tower
end
