module

public import Quench.Thermal.Towers.Ratios

/-!
# A cutoff for increasing the moment order

An order s at which the sum is already finite controls the larger
order t by imposing an upper bound L times the old weight. The
previous ratio comparison gives a column estimate independent of L.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

namespace Offsets

def fee (o : Offsets) (b e : ℝ) := (1-o.Λ e) / 4 / o.Λ b

structure Step (o : Offsets) (b e s t : ℝ) : Prop where
  strip : o.Strip b
  eps : e ∈ Ioo 0 o.γ
  base : b < s
  small : s ≤ 0
  order : s ≤ t
  top : t ≤ e
  size : t-s ≤ o.fee b e * (s-b)

def clip (o : Offsets) (s t L : ℝ) (i : ℕ) := min (o.v t i) (L * o.v s i)

variable {o : Offsets} {b e s t L : ℝ}

theorem fee_pos (hb : o.Strip b) (he : e ∈ Ioo 0 o.γ) : 0 < o.fee b e :=
  div_pos (div_pos (sub_pos.mpr (o.Λ_lt he)) (by norm_num)) (o.Λ_pos hb)

namespace Step

variable (h : o.Step b e s t)

include h

theorem start : o.Strip s := ⟨h.strip.1.trans h.base,h.small.trans_lt o.δ_mem.1⟩
theorem finish : o.Strip t :=
  ⟨h.start.1.trans_le h.order,h.top.trans_lt (h.eps.2.trans o.γ_lt)⟩

theorem fee_le (i : ℕ) : o.fee b e * o.q b i ≤ (1-o.Λ e)/4 := by
  have hu := o.q_lt h.strip (h.base.trans_le (h.small.trans o.p_pos.le)) i
  refine (mul_le_mul_of_nonneg_left hu.le (fee_pos h.strip h.eps).le).trans_eq ?_
  exact div_mul_cancel₀ _ (o.Λ_pos h.strip).ne'

theorem positive (hL : 0 < L) (i : ℕ) : 0 < o.clip s t L i :=
  lt_min (o.v_pos h.finish i) (mul_pos hL (o.v_pos h.start i))

theorem clip_bound (hL : 0 < L) : Bound (o.v s) (o.clip s t L) :=
  Bound.of_nonneg (fun i => (h.positive hL i).le) hL.le fun _ => min_le_right _ _

theorem clip_sum (hL : 0 < L) (i : ℕ) : Summable (fun j => o.Q j i * o.clip s t L j) :=
  ((o.Q_column h.start).map (h.clip_bound hL)).sum i

theorem clip_ratio (hL : 0 < L) (i j : ℕ) :
    rel (o.v s) j i - o.fee b e * rel (o.v b) j i ≤ rel (o.clip s t L) j i := by
  have hb := o.rel_loss h.strip h.start h.finish h.base.le h.order (fee_pos h.strip h.eps).le
    h.size j i
  have hs : rel (o.v s) j i - o.fee b e * rel (o.v b) j i ≤ rel (o.v s) j i :=
    sub_le_self _ (mul_nonneg (fee_pos h.strip h.eps).le (div_pos (o.v_pos h.strip j)
      (o.v_pos h.strip i)).le)
  apply (le_div_iff₀ (h.positive hL i)).mpr
  refine le_min ?_ ?_
  · refine (mul_le_mul_of_nonneg_right hb (h.positive hL i).le).trans ?_
    rw [rel]
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _)
      (div_pos (o.v_pos h.finish j) (o.v_pos h.finish i)).le).trans_eq
        (div_mul_cancel₀ _ (o.v_pos h.finish i).ne')
  refine (mul_le_mul_of_nonneg_right hs (h.positive hL i).le).trans ?_
  rw [rel]
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _)
    (div_pos (o.v_pos h.start j) (o.v_pos h.start i)).le).trans_eq ?_
  rw [mul_left_comm,div_mul_cancel₀ _ (o.v_pos h.start i).ne']

theorem clip_lower (hL : 0 < L) (i : ℕ) :
    (o.q s i - o.fee b e * o.q b i) * o.clip s t L i ≤ act o.Q (o.clip s t L) i := by
  have hh (a : ℝ) (ha : o.Strip a) :
      HasSum (fun j => o.Q j i * rel (o.v a) j i) (o.q a i) := by
    have he := (o.Q_hasSum ha i).div_const (o.v a i)
    rw [mul_div_cancel_right₀ _ (o.v_pos ha i).ne'] at he
    exact he.congr_fun fun _ => (mul_div_assoc _ _ _).symm
  have hc := (h.clip_sum hL i).hasSum.div_const (o.clip s t L i)
  refine (le_div_iff₀ (h.positive hL i)).mp (hasSum_le (fun j => ?_)
    ((hh s h.start).sub ((hh b h.strip).mul_left (o.fee b e))) hc)
  rw [mul_left_comm (o.fee b e),← mul_sub,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h.clip_ratio hL i j) (o.Q_pos _ _).le

theorem clip_cross (hL : 0 < L) {j i : ℕ} (hji : j ≤ i) :
    o.clip s t L i * o.v e j ≤ o.clip s t L j * o.v e i := by
  have he := o.strip_pos h.eps
  unfold clip
  rw [min_mul_of_nonneg _ _ (o.v_pos he _).le,min_mul_of_nonneg _ _ (o.v_pos he _).le]
  refine min_le_min ?_ ?_
  · exact (o.v_cross h.finish h.top hji).trans_eq (mul_comm _ _)
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((o.v_cross h.start (h.order.trans h.top) hji).trans_eq
    (mul_comm _ _)) hL.le

theorem clip_base (hL : 0 < L) {j i : ℕ} (hji : j ≤ i) :
    o.clip s t L j * o.v b i ≤ o.clip s t L i * o.v b j := by
  unfold clip
  rw [min_mul_of_nonneg _ _ (o.v_pos h.strip _).le,min_mul_of_nonneg _ _ (o.v_pos h.strip _).le]
  refine min_le_min ?_ ?_
  · exact (mul_comm _ _).trans_le (o.v_cross h.strip (h.base.le.trans h.order) hji)
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_comm _ _).trans_le
    (o.v_cross h.strip h.base.le hji)) hL.le

end Step
end Offsets

end Quench.Tower
end
