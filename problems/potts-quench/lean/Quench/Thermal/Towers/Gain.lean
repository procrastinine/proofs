module

public import Quench.Thermal.Towers.Crossing

/-!
# Gaining a positive amount of moment

A subcritical bound at comparable levels also controls the cost of
crossing from a much larger level. The intertwining equation then
bounds the clipped moment uniformly in the cutoff. Fatou's inequality
increases the order without complex continuation.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

namespace Offsets

def errorWeight (o : Offsets) (b e : ℝ) :=
  ordered (o.v b) (fun j => J j ^ (2*e-b))

namespace Step

variable {o : Offsets} {b e s t L : ℝ} {μ : Matrix} (h : o.Step b e s t)

include h

theorem cost_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L, 0 < L → ∀ j, o.cost b e s t L j ≤ C * J j ^ (2*e-b) := by
  have hh := (((o.v_power h.finish).mul (o.v_power (o.strip_pos h.eps))).div
    (o.v_power h.strip)).bound (power_J (2*e-b)) (by linarith [h.top])
  obtain ⟨C,hC,hc⟩ := hh.scale 2
  refine ⟨C,hC,fun L hL j => ?_⟩
  refine le_trans ?_ ((le_abs_self _).trans (hc j))
  dsimp only [cost]
  rw [← mul_div_assoc,← mul_assoc]
  have hv := (o.v_pos (o.strip_pos h.eps) j).le
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) hv) (o.v_pos h.strip _).le

private theorem ordered_estimate :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ L, 0 < L → ∀ i j, j ≤ i →
      (1-o.Λ e)/2 * ordered (o.clip s t L) (o.v e) i j ≤
      diff o.Q (o.orient s t e L) i j + A * o.errorWeight b e i j := by
  obtain ⟨C,hC,hc⟩ := h.shortfall
  obtain ⟨D,hD,hd⟩ := h.cost_bound
  obtain ⟨B,hB,hb⟩ := (o.v_power (o.strip_pos h.eps)).bound
    (power_J (2*e-b)) (by linarith [h.base,h.small,h.eps.1])
  have hp := o.Λ_pos h.strip
  refine ⟨C*B+o.Λ b*D,by positivity,fun L hL i j hj => ?_⟩
  have hi := o.v_pos h.strip i
  have hj' := o.v_pos (o.strip_pos h.eps) j
  have hh := mul_le_mul_of_nonneg_right (hc L hL i) hj'.le
  have he := mul_le_mul_of_nonneg_left (hd L hL j) (mul_pos hp hi).le
  have hu := mul_le_mul_of_nonneg_left (hb j) (mul_nonneg hC hi.le)
  rw [abs_of_pos hj'] at hu
  rw [ordered_eq _ _ hj,errorWeight,ordered_eq _ _ hj]
  linarith only [hh,he,hu,h.difference hL i j]

theorem estimate :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ L, 0 < L → ∀ i j,
      (1-o.Λ e)/2 * ordered (o.clip s t L) (o.v e) i j ≤
      diff o.Q (o.orient s t e L) i j + A * o.errorWeight b e i j := by
  obtain ⟨A,hA,hh⟩ := h.ordered_estimate
  refine ⟨A,hA,fun L hL i j => ?_⟩
  rcases le_total j i with hij|hij
  · exact hh L hL i j hij
  have he := hh L hL j i hij
  rw [ordered_symm,errorWeight,ordered_symm _ _ j i,diff,add_comm (left _ _ j i)] at he
  exact he

theorem clip_finite (hL : 0 < L) (hμ : Positive μ) (hm : FiniteTest μ (o.rect s e)) :
    FiniteTest μ (ordered (o.clip s t L) (o.v e)) := by
  refine hμ.mono (hm.const_mul L)
    (fun i j => (mul_pos (h.positive hL _) (o.v_pos (o.strip_pos h.eps) _)).le)
    (fun i j => ?_)
  rw [ordered,rect,ordered,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (min_le_right _ _) (o.v_pos (o.strip_pos h.eps) _).le

theorem cutoff_limit (i : ℕ) :
    Tendsto (fun n => o.clip s t (J n) i) atTop (𝓝 (o.v t i)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [J_tendsto.eventually (eventually_ge_atTop (o.v t i / o.v s i))] with n hn
  exact (min_eq_left ((div_le_iff₀ (o.v_pos h.start _)).mp hn)).symm

theorem gain (hμ : Positive μ) (hi : Intertwines o.Q μ) (hm : FiniteTest μ (o.rect s e))
    (hw : FiniteTest μ (o.errorWeight b e)) : FiniteTest μ (o.rect t e) := by
  obtain ⟨A,_,ha⟩ := h.estimate
  have hh := half_pos (sub_pos.mpr (o.Λ_lt h.eps))
  let F (n : ℕ) := ordered (o.clip s t (J n)) (o.v e)
  refine hμ.fatou (C := A * total μ (o.errorWeight b e) / ((1-o.Λ e)/2)) (f := F)
    (fun n i j => (mul_pos (h.positive (J_pos n) _) (o.v_pos (o.strip_pos h.eps) _)).le)
    (fun n => h.clip_finite (J_pos n) hμ hm) (fun n => ?_)
    (fun i j => (h.cutoff_limit (max i j)).mul_const _)
  obtain ⟨hd,hz⟩ := hi.diff (fun _ _ => (o.Q_pos _ _).le) hμ
    (h.admissible (J_pos n) hμ hm) (directed_anti _ _)
  have ht := hμ.total_le ((h.clip_finite (J_pos n) hμ hm).const_mul _)
    (hd.add (hw.const_mul A)) (ha (J n) (J_pos n))
  rw [total_const_mul,hd.total_add (hw.const_mul A),hz,zero_add,total_const_mul] at ht
  rw [le_div_iff₀ hh,mul_comm]
  exact ht

end Step
end Offsets

end Quench.Tower
end
