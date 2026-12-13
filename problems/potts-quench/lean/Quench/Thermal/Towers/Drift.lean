module

public import Quench.Thermal.Towers.Order

/-!
# A drift bound with one exceptional state

The exact moments give a strictly negative drift outside a finite set.
Adding a constant off zero corrects the drift at every other state,
because the probability of going to zero is positive.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

theorem Power.grow {f : ℕ → ℝ} {r : ℝ} (h : Power f r) (hr : 0 < r) :
    Tendsto f atTop atTop := by
  obtain ⟨C,hC,hc⟩ := h.lower
  refine tendsto_atTop_mono (f := fun i => C⁻¹ * J i ^ r) ?_
    (((tendsto_rpow_atTop hr).comp J_tendsto).const_mul_atTop (inv_pos.mpr hC))
  intro i
  exact (inv_mul_le_iff₀ hC).mpr (hc i)

namespace Offsets

variable (o : Offsets) {r : ℝ}

theorem v_ones (hr : 0 ≤ r) (hu : o.Strip r) : Bound (o.v r) ones := by
  have h := (o.v_power o.strip_zero).bound (o.v_power hu) hr
  rwa [show o.v 0 = ones from funext o.v_zero] at h

private theorem drift_base (hr : r ∈ Ioo 0 o.γ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, 1 ≤
      (1-o.moment (2*o.α) r i) * o.v r i + B * o.P 0 i := by
  let d (i : ℕ) := (1-o.moment (2*o.α) r i) * o.v r i
  have hθ := o.strip_pos hr
  have hp : 0 < (1-o.Λ r)/2 := by linarith [o.Λ_lt hr]
  have hh := (o.moment_limit (by linarith [o.positive] : 0 < 2*o.α) hθ).const_sub 1
  have hu := ((o.v_power hθ).grow hr.1).const_mul_atTop hp
  have he : (fun i => max 0 ((1-d i) / o.P 0 i)) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [hu.eventually (eventually_ge_atTop 1),
      hh.eventually (le_mem_nhds (by linarith : (1-o.Λ r)/2 < 1-o.Λ r))] with i ht hk
    have hi : 1 ≤ d i := ht.trans (mul_le_mul_of_nonneg_right hk (o.v_pos hθ i).le)
    exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) (o.P_pos 0 i).le)
  obtain ⟨B,hB⟩ := he.tendsto.bddAbove_range
  have hb (i : ℕ) : max 0 ((1-d i) / o.P 0 i) ≤ B := hB (mem_range_self i)
  refine ⟨B,(le_max_left _ _).trans (hb 0),fun i => ?_⟩
  have hi := (div_le_iff₀ (o.P_pos 0 i)).mp ((le_max_right _ _).trans (hb i))
  exact sub_le_iff_le_add'.mp hi

theorem drift (hr : r ∈ Ioo 0 o.γ) :
    ∃ V : ℕ → ℝ, (∀ i, 0 ≤ V i) ∧ Bound (o.v r) V ∧
      ∀ i, i ≠ 0 → 1 + act o.P V i ≤ V i := by
  obtain ⟨B,hB,h⟩ := o.drift_base hr
  let V (i : ℕ) := o.v r i + B - (if i = 0 then B else 0)
  have hθ := o.strip_pos hr
  have hp (i : ℕ) : 0 ≤ V i := by
    have hh := o.v_pos hθ i
    unfold V
    split <;> linarith
  refine ⟨V,hp,?_,fun i hi => ?_⟩
  · obtain ⟨C,hC,hc⟩ := o.v_ones hr.1.le hθ
    refine Bound.of_nonneg hp (by positivity : 0 ≤ 1+B*C) fun i => ?_
    have hk : B ≤ B * (C * o.v r i) :=
      le_mul_of_one_le_right hB (by simpa [ones] using hc i)
    unfold V
    split <;> linarith
  have hh := ((o.D_hasSum (by linarith [o.positive] : 0 < 2*o.α) hθ i).add
    ((o.P_hasSum i).mul_right B)).sub (hasSum_ite_eq 0 (o.P 0 i * B))
  have hs : HasSum (fun j => o.P j i * V j)
      (o.moment (2*o.α) r i * o.v r i + 1*B - o.P 0 i * B) := by
    refine hh.congr_fun fun j => ?_
    unfold V
    by_cases hj : j = 0
    · subst j; simp only [ite_true,P]; ring
    simp only [hj,ite_false,P]
    ring
  rw [act,hs.tsum_eq]
  unfold V
  rw [ite_eq_right hi]
  linarith [h i]

end Offsets

end Quench.Tower
end
