module

public import Quench.Thermal.Towers.Column

/-!
# Excluding the upper family from a product moment

Take two exponents on opposite sides of the midpoint of the interval
of contraction. Their limiting column moments coincide, but the upper
exponent has a strictly larger moment in every finite column. The
difference in the intertwining equation is positive after pairing the
entries related by reflection.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

variable {w f : ℕ → ℝ} {D ν F : Matrix} {a b : ℝ}

theorem Power.bound (hf : Power f a) (hw : Power w b) (hab : a ≤ b) : Bound w f := by
  obtain ⟨C,hC,h⟩ := hf.upper
  obtain ⟨B,hB,k⟩ := hw.lower
  refine Bound.of_nonneg (fun i => (hf.pos i).le) (mul_pos hC hB).le fun i => ?_
  rw [mul_assoc]
  exact (h i).trans (mul_le_mul_of_nonneg_left
    ((rpow_le_rpow_of_exponent_le (one_le_J i) hab).trans (k i)) hC.le)

theorem Column.of_limit (hD : ∀ i j, 0 ≤ D i j) (hf : ∀ i, 0 < f i)
    {k : ℕ → ℝ} (hs : ∀ i, HasSum (fun j => D j i * f j) (k i * f i))
    (hl : Tendsto k atTop (𝓝 a)) : Column D f f := by
  obtain ⟨C,hC⟩ := hl.bddAbove_range
  refine Column.nonneg hD (fun i => (hf i).le) (fun i => (hs i).summable)
    (Bound.of_nonneg (fun _ => tsum_nonneg fun _ => mul_nonneg (hD _ _) (hf _).le)
      (le_max_left (0:ℝ) C) fun i => ?_)
  rw [Quench.Tower.act,(hs i).tsum_eq]
  exact mul_le_mul_of_nonneg_right ((hC (mem_range_self i)).trans (le_max_right _ _)) (hf i).le

theorem Positive.zero (hν : Positive ν) (hf : FiniteTest ν F) (hp : ∀ i j, 0 < F i j)
    (hz : total ν F = 0) : ∀ i j, ν i j = 0 := by
  intro i j
  have hh : ν i j * F i j ≤ 0 := (hf.summable.le_tsum (i,j) fun _ _ =>
    mul_nonneg (hν.nonneg _ _) (hp _ _).le).trans_eq hz
  exact le_antisymm (nonpos_of_mul_nonpos_left hh (hp i j)) (hν.nonneg _ _)

namespace Offsets

variable (o : Offsets) {r s : ℝ}

theorem v_pos (hr : o.Strip r) (i : ℕ) : 0 < o.v r i := (o.v_power hr).pos i

theorem P_column (hr : o.Strip r) : Column o.P (o.v r) (o.v r) := by
  have ht : 0 < 2*o.α := by linarith [o.positive]
  exact Column.of_limit (fun _ _ => (o.P_pos _ _).le) (o.v_pos hr)
    (o.D_hasSum ht hr) (o.moment_limit ht hr)

theorem Q_column (hr : o.Strip r) : Column o.Q (o.v r) (o.v r) :=
  Column.of_limit (fun _ _ => (o.Q_pos _ _).le) (o.v_pos hr)
    (o.Q_hasSum hr) (o.q_limit hr)

private def gapTest (r s : ℝ) (i j : ℕ) :=
  tensor (act o.Q (o.v s)) (o.v r) i j - tensor (o.v s) (act o.Q (o.v r)) i j

private theorem gapTest_eq (hr : o.Strip r) (hs : o.Strip s) (i j : ℕ) :
    o.gapTest r s i j = o.v s i * o.v r j * (o.q s i - o.q r j) := by
  rw [gapTest,tensor,tensor,act,act,(o.Q_hasSum hr j).tsum_eq,(o.Q_hasSum hs i).tsum_eq]
  ring

private theorem gapTest_ordered (hr : r ∈ Ioo 0 o.γ) (hs : s ∈ Ioo 0 o.γ) (hrs : r < s)
    (hpair : r+s = o.γ) {i j : ℕ} (hji : j ≤ i) :
    0 < o.gapTest r s i j + o.gapTest r s j i := by
  have hu := o.strip_pos hr
  have hv := o.strip_pos hs
  have hc := o.q_compare hu hv hrs hpair
  have hm : o.q r j < o.q s i :=
    (hc j).trans_le ((o.q_increasing hv (hs.2.trans o.γ_lt_p)).monotone hji)
  have hw := o.v_cross hu hrs.le hji
  have hh := mul_le_mul_of_nonneg_right hw (sub_pos.mpr hm).le
  rw [o.gapTest_eq hu hv,o.gapTest_eq hu hv]
  have hk := mul_pos (mul_pos (o.v_pos hv j) (o.v_pos hu i))
    (add_pos (sub_pos.mpr (hc i)) (sub_pos.mpr (hc j)))
  linarith

theorem exclusion_pair (hν : Positive ν) (hi : Intertwines o.Q ν)
    (hr : r ∈ Ioo 0 o.γ) (hs : s ∈ Ioo 0 o.γ) (hrs : r < s) (hpair : r+s = o.γ)
    (hm : Moment ν (o.v s)) : ∀ i j, ν i j = 0 := by
  have hu := o.strip_pos hr
  have hv := o.strip_pos hs
  have h1 := Bound.self (fun i => (o.v_pos hv i).le)
  have h2 := (o.v_power hu).bound (o.v_power hv) hrs.le
  have k1 := o.Q_column hv
  have k2 := k1.map h2
  have he := hi.pair (fun _ _ => (o.Q_pos _ _).le) hν hm h1 h2 k1 k2
  have ha := hν.test hm k1.act h2
  have hb := hν.test hm h1 k2.act
  have hc : FiniteTest ν (o.gapTest r s) := ha.sub hb
  have hz : total ν (o.gapTest r s) = 0 := (ha.total_sub hb).trans (sub_eq_zero.mpr he)
  have ht := hν.transpose_sum hc
  refine hν.zero (hc.add ht) (fun i j => ?_) ?_
  · rcases le_total j i with h|h
    · exact o.gapTest_ordered hr hs hrs hpair h
    · rw [add_comm]
      exact o.gapTest_ordered hr hs hrs hpair h
  rw [hc.total_add ht,hν.transpose_total,hz,add_zero]

/-- A product moment of any order strictly above half the contraction
interval suffices. -/
theorem exclusion (hν : Positive ν) (hi : Intertwines o.Q ν)
    (hs : o.γ/2 < s) (hu : s < o.γ) (hm : Moment ν (o.v s)) : ∀ i j, ν i j = 0 :=
  o.exclusion_pair hν hi (r := o.γ-s)
    ⟨by linarith,by linarith [o.γ_pos]⟩ ⟨by linarith [o.γ_pos],hu⟩
    (by linarith) (by ring) hm

end Offsets

end Quench.Tower
end
