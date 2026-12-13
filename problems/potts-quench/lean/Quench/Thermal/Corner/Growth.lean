module

public import Quench.Thermal.Corner.Sector
public import Quench.Thermal.OffsetCriterion

/-!
# Growth improvement down to the dimension of the lower family
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Thermal.Corner

open Complex Metric MeasureTheory
open scoped Real
open Potts.HarmonicBox

variable {δ ε s p u R c y : ℝ} {z : ℂ} {K : ℂ → ℂ} {H : ℝ → ℝ}

open Quench.Tower

variable {τ : Measure Transfer} {o : Offsets} {F : ℕ → ℝ → ℂ → ℂ} {b t : ℝ}

theorem step (T : RotatedTraces F (spatial τ)) (ho : TwoOffsets τ o)
    (h : TransferGrowth τ b) (hb : b < 4*o.β) (hp : 4*o.α < p)
    (hle : p ≤ b) (hd : b-p < 4*(o.β-o.α)-2) : TransferGrowth τ p := by
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min hb (show b < p + 4*(o.β-o.α)-2 by linarith))
  obtain ⟨hl,hu⟩ := lt_min_iff.mp hs'
  have hps := hle.trans hs.le
  obtain ⟨t,ht,c,hc,hv⟩ := common_phase o hp hl hps (by linarith)
  have hs₀ : 0 ≤ s := by linarith [o.positive]
  have hs₁ : s ≤ 5 := by linarith [o.upper,o.positive]
  exact ⟨h.integrable,(data T h ht).gain h.near hs hs₁ hs₀ hps hc (sector F h ho hv)⟩

theorem relax (h : TransferGrowth τ b) (hle : b ≤ p) : TransferGrowth τ p := by
  obtain ⟨C,hC,hc⟩ := h.near
  refine ⟨h.integrable,C,hC,fun y hy hy' => ?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hy hy' hle)
    (integral_nonneg fun _ => (decay_pos _ _).le)) (hc y hy hy')

/-- In the presence of the two offsets, every exponent below 4β can
be improved to any exponent strictly above 4α. -/
theorem improve (T : RotatedTraces F (spatial τ)) (ho : TwoOffsets τ o)
    (h : TransferGrowth τ b) (hb : b < 4*o.β) (hp : 4*o.α < p) : TransferGrowth τ p := by
  let d := 2*(o.β-o.α)-1
  have hd : 0 < d := by unfold d; linarith [o.gap]
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-p)/d)
  have hle : b ≤ p + n*d := by linarith [(div_lt_iff₀ hd).mp hn]
  clear hn
  induction n generalizing b with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at hle
    exact relax h hle
  | succ n ih =>
    push_cast at hle
    rcases le_or_gt b p with h₁|h₁
    · exact relax h h₁
    let q := max p (b-d)
    have hq : q ≤ b := max_le h₁.le (sub_le_self _ hd.le)
    have hq' : b-q ≤ d := sub_le_comm.mp (sub_le_iff_le_add.mpr
      (by linarith [show b-d ≤ q from le_max_right _ _]))
    have hu := step T ho h hb (hp.trans_le (le_max_left p (b-d))) hq
      (show b-q < 4*(o.β-o.α)-2 by unfold d at hq'; linarith [o.gap])
    exact ih hu (hq.trans_lt hb) (max_le (le_add_of_nonneg_right (by positivity)) (by linarith))

theorem sparse (T : RotatedTraces F (spatial τ)) (ho : TwoOffsets τ o)
    (h : TransferGrowth τ b) (hb : b < 4*o.β) :
    ∃ u < 2, TransferGrowth τ u ∧ SparseOffsets τ o := by
  have hl : 4*o.α < min (2*o.p) o.B := by
    unfold Offsets.p Offsets.B
    apply lt_min <;> linarith [o.gap,o.upper]
  obtain ⟨u,hu,hu'⟩ := exists_between hl
  have hg := improve T ho h hb hu
  exact ⟨u,by linarith [(lt_min_iff.mp hu').2,o.B_mem.2],hg,ho,u,hu',hg.count⟩

end Quench.Thermal.Corner
end
