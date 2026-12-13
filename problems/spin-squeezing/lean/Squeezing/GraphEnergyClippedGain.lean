module

public import Squeezing.GraphEnergyClippedWeight

@[expose] public section

/-!
# The exchange cost of a conserved quench with a centered multiplier

For any nonconstant mode the test may include a multiple of the
Laplacian symbol for free in the signed integral. Keeping only positive
contributions also controls its second moment.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset
open scoped ComplexConjugate

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
open scoped Classical
variable {A : Mode Γ → ℝ} {E g μ : ℝ}
namespace Walk
variable (p : Walk Γ)
variable {c b : ℝ}


theorem witness_eq (hp : p.connected) (A : Mode Γ → ℝ) (c : ℝ) (k : Mode Γ) :
    p.rate k * p.witness A c k * (p.average A-A k) = p.gain A c k := by
  rw [witness,gain]
  split
  · rename_i hk
    have h0 : k ≠ 0 := by
      rintro rfl
      rw [p.offset_zero,zero_mul] at hk
      exact hk.false
    rw [mul_div_cancel₀ _ (hp k h0).ne',max_eq_left hk.le]
  rename_i hk
  rw [mul_zero,zero_mul,max_eq_right (le_of_not_gt hk)]

theorem witness_cost (hp : p.connected) (ha : Valid A) (hc : c ≤ 1) (k : Mode Γ) :
    p.rate k * (p.witness A c k)^2 * (4*A k+2) ≤
      4*((p.offset c k)^2/p.rate k+p.gain A c k) := by
  rw [witness,gain]
  split
  · rename_i hk
    have h0 : k ≠ 0 := by
      rintro rfl
      rw [p.offset_zero,zero_mul] at hk
      exact hk.false
    have hr := hp k h0
    have ht : 0 ≤ p.rate k + p.offset c k := by linarith only [p.offset_min hc k]
    rw [max_eq_left hk.le]
    field_simp
    linarith only [mul_nonneg ht hk.le,
      mul_le_mul_of_nonneg_right (p.average_le ha) (sq_nonneg (p.offset c k))]
  rename_i hk
  rw [max_eq_right (le_of_not_gt hk),add_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,
    zero_mul]
  exact mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) (p.rate_nonneg _))

theorem gain_sq (hp : p.connected) (z : p.Estimate A E) (hc : c ≤ 1) :
    (p.gainSum A c)^2 ≤ 36*E*(p.inverseCost c + p.gainSum A c) := by
  have ht := p.common_dual z (p.witness A c)
  simp only [p.witness_eq hp] at ht
  have he := sum_le_sum (s:=univ) fun k _ => p.witness_cost hp z.toValid hc k
  rw [←Finset.mul_sum,sum_add_distrib] at he
  refine ht.trans ((mul_le_mul_of_nonneg_left he
    (mul_nonneg (by norm_num) z.energy)).trans_eq ?_)
  unfold inverseCost gainSum
  ring

theorem gain_conserved (hp : p.connected) (z : p.Estimate A E) (hc : c ≤ 1)
    (hb : (volume Γ-1)*b = volume Γ/4-A 0) (hg : 0 < g) (hs : g ≤ 1/144)
    (he : E = g * (volume Γ * (p.average A-b))) :
    E ≤ 288*g^2*p.inverseCost c ∧ p.gainSum A c ≤ 144*g*p.inverseCost c := by
  have hf := p.gain_nonneg A c
  have hr := p.inverseCost_nonneg c
  have hu : E ≤ 2*g*p.gainSum A c := by
    linarith only [he,mul_le_mul_of_nonneg_left (p.offset_cost z.toValid hb c) hg.le]
  suffices hv : p.gainSum A c ≤ 144*g*p.inverseCost c from
    ⟨by linarith only [hu,mul_le_mul_of_nonneg_left hv hg.le],hv⟩
  rcases hf.eq_or_lt with h|h
  · rw [←h]
    positivity
  apply le_of_mul_le_mul_left _ h
  linarith only [p.gain_sq hp z hc,
    mul_le_mul_of_nonneg_right hu (add_nonneg hr hf),
    mul_le_mul_of_nonneg_right hs (sq_nonneg (p.gainSum A c))]

end Walk


end Squeezing.GraphEnergy.Clipped
