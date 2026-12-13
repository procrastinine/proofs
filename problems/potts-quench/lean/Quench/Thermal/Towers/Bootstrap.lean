module

public import Quench.Thermal.Towers.Gain

/-!
# A product moment from one mixed bound

The increment has a common positive lower bound until the order
reaches zero. Finitely many steps followed by one more positive
increment suffice. The result only uses the upper family's own
intertwining equation.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

namespace Offsets

variable {o : Offsets} {b a e : ℝ} {μ : Matrix}

private theorem reach_zero (hμ : Positive μ) (hi : Intertwines o.Q μ) (hb : o.Strip b)
    (he : e ∈ Ioo 0 o.γ) (ha : b < a) (hw : FiniteTest μ (o.errorWeight b e))
    (n : ℕ) {s : ℝ} (hs : a ≤ s) (hu : s ≤ 0)
    (hd : -s ≤ (n:ℝ) * (o.fee b e * (a-b))) (hm : FiniteTest μ (o.rect s e)) :
    FiniteTest μ (o.rect 0 e) := by
  have hk := fee_pos hb he
  have hp := mul_pos hk (sub_pos.mpr ha)
  induction n generalizing s with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hd
    rwa [show (0:ℝ) = s by linarith]
  | succ n ih =>
    let t := min 0 (s + o.fee b e * (a-b))
    have hst : s ≤ t := le_min hu (le_add_of_nonneg_right hp.le)
    have ht : t ≤ 0 := min_le_left _ _
    have hx : o.Step b e s t := by
      refine ⟨hb,he,ha.trans_le hs,hu,hst,ht.trans he.1.le,?_⟩
      have hf : t ≤ s + o.fee b e * (a-b) := min_le_right _ _
      exact (sub_le_iff_le_add'.mpr hf).trans
        (mul_le_mul_of_nonneg_left (by linarith) hk.le)
    refine ih (hs.trans hst) ht ?_ (hx.gain hμ hi hm hw)
    rw [Nat.cast_succ,add_mul,one_mul] at hd
    unfold t
    rw [neg_le]
    exact le_min (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) hp.le)) (by linarith)

theorem bootstrap (hμ : Positive μ) (hi : Intertwines o.Q μ) (hb : o.Strip b)
    (he : e ∈ Ioo 0 o.γ) (ha : b < a) (hn : a ≤ 0)
    (hm : FiniteTest μ (o.rect a e)) (hw : FiniteTest μ (o.errorWeight b e)) :
    ∃ r : ℝ, o.Strip r ∧ 0 < r ∧ Moment μ (o.v r) := by
  have hp := mul_pos (fee_pos hb he) (sub_pos.mpr ha)
  obtain ⟨n,hN⟩ := exists_nat_gt (-a / (o.fee b e * (a-b)))
  have hz := reach_zero hμ hi hb he ha hw n le_rfl hn ((div_lt_iff₀ hp).mp hN).le hm
  let t := min e (o.fee b e * (a-b))
  have ht : 0 < t := lt_min he.1 hp
  have hh : o.Step b e 0 t := by
    refine ⟨hb,he,ha.trans_le hn,le_rfl,ht.le,min_le_left _ _,?_⟩
    rw [sub_zero]
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (by linarith) (fee_pos hb he).le)
  have hv := hh.gain hμ hi hz hw
  obtain ⟨C,hC,hc⟩ := (o.v_power hh.finish).bound (o.v_power (o.strip_pos he)) hh.top
  refine ⟨t,hh.finish,ht,hμ.mono (hv.const_mul C) (fun i j =>
    (mul_pos (o.v_pos hh.finish _) (o.v_pos hh.finish _)).le) fun i j => ?_⟩
  have hk (i j : ℕ) (hji : j ≤ i) : o.v t i * o.v t j ≤ C * o.rect t e i j := by
    rw [rect,ordered_eq _ _ hji,mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hc j)) (o.v_pos hh.finish _).le
  rcases le_total j i with h|h
  · exact hk _ _ h
  rw [tensor,mul_comm,rect,ordered_symm]
  exact hk _ _ h

end Offsets

theorem Compatible.split {o : Offsets} {ν μ : Matrix} {b a e : ℝ} (h : Compatible o ν μ)
    (hb : o.Strip b) (he : e ∈ Ioo 0 o.γ) (ha : b < a) (hn : a ≤ 0)
    (hv : Moment ν (o.v a)) (hm : FiniteTest μ (o.rect a e))
    (hw : FiniteTest μ (o.errorWeight b e)) :
    Moment ν ones ∧ (∀ i j, μ i j = 0) ∧
      ∀ i j, ν i j = o.law i * o.law j * mass ν := by
  obtain ⟨r,hr,hp,hu⟩ := Offsets.bootstrap h.upper h.Q hb he ha hn hm hw
  exact h.rigidity ⟨hb.1.trans ha,hn.trans_lt o.δ_mem.1⟩ hv hr hp hu

end Quench.Tower
end
