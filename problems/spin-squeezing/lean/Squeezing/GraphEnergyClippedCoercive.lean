module

public import Squeezing.GraphEnergyClippedEstimate

@[expose] public section

/-!
# The energy form and the discrepancy in nonconstant modes

The level b is fixed by the mean square of the conserved total charge.
Energy conservation from a symmetric spin input then controls the full
sum of absolute differences from this level.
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


variable {b : ℝ}

omit [Fintype Γ] in
theorem abs_identity (x : ℝ) : |x| = x + 2*max (-x) 0 := by
  rcases le_total 0 x with h|h
  · rw [max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h]; ring
  rw [max_eq_left (neg_nonneg.mpr h),abs_of_nonpos h]
  ring

theorem sum_level (ha : Valid A) (hb : (volume Γ-1)*b = volume Γ/4-A 0)
    (a : ℝ) :
    ∑ k ∈ univ.erase (0 : Mode Γ), (a-A k) = (volume Γ-1)*(a-b) := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_erase_eq_sub (mem_univ _),ha.total,
    card_erase_of_mem (mem_univ _),card_univ,AddChar.card_eq,
    Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos),Nat.cast_one,←hb]
  unfold volume
  ring

theorem excess_cost (ha : Valid A) (hb : (volume Γ-1)*b = volume Γ/4-A 0) :
    volume Γ * (p.average A-b) ≤ 10*p.deficit A := by
  rcases le_total (p.average A) b with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos (vol_pos Γ).le (sub_nonpos.mpr h)).trans
      (mul_nonneg (by norm_num) (p.deficit_nonneg A))
  have hv : (volume Γ-1)*(p.average A-b) ≤ 5*p.deficit A := by
    rw [←sum_level ha hb]
    refine le_trans ?_ (p.common_gap ha le_rfl)
    exact sum_le_sum fun _ _ => le_max_left _ _
  linarith only [hv,mul_le_mul_of_nonneg_right p.two_le (sub_nonneg.mpr h)]

theorem discrepancy (ha : Valid A) (hb : (volume Γ-1)*b = volume Γ/4-A 0)
    (hh : b ≤ p.average A) :
    ∑ k ∈ univ.erase (0 : Mode Γ), |A k-b| ≤ 10*p.deficit A := by
  have he (k : Mode Γ) : |A k-b| = 2*max (b-A k) 0 - (b-A k) := by
    rw [abs_identity,neg_sub]
    ring
  simp only [he,sum_sub_distrib,←Finset.mul_sum,sum_level ha hb b,sub_self,mul_zero,sub_zero]
  linarith only [p.common_gap ha hh]

theorem coercive (z : p.Estimate A E) (hb : (volume Γ-1)*b = volume Γ/4-A 0)
    (hg : 0 < g) :
    E - g * (volume Γ * (p.average A-b)) ≥ E/2 - 205*g^2*p.trace g := by
  have hu := p.excess_cost z.toValid hb
  have hd := p.clipped z hg.le (fun k _ => add_pos_of_nonneg_of_pos (p.rate_nonneg _) hg)
  have hs := p.trace_nonneg hg.le
  have hv := sq_nonneg (Real.sqrt E - 20*g*Real.sqrt (p.trace g))
  rw [sub_sq,Real.sq_sqrt z.energy,mul_pow,Real.sq_sqrt hs] at hv
  rw [Real.sqrt_mul z.energy] at hd
  linarith only [hv,mul_le_mul_of_nonneg_left hu hg.le,mul_le_mul_of_nonneg_left hd hg.le]

theorem conserved (z : p.Estimate A E) (hb : (volume Γ-1)*b = volume Γ/4-A 0)
    (hg : 0 < g) (he : E = g * (volume Γ * (p.average A-b))) :
    E ≤ 410*g^2*p.trace g ∧
      ∑ k ∈ univ.erase (0 : Mode Γ), |A k-b| ≤ 425*g*p.trace g := by
  have hu : E ≤ 410*g^2*p.trace g := by linarith only [he,p.coercive z hb hg]
  refine ⟨hu,?_⟩
  have hh : b ≤ p.average A := by
    by_contra! h
    exact (not_lt_of_ge z.energy) (he.trans_lt (mul_neg_of_pos_of_neg hg
      (mul_neg_of_pos_of_neg (vol_pos Γ) (sub_neg.mpr h))))
  have hs := p.trace_nonneg hg.le
  have hv : Real.sqrt (E*p.trace g) ≤ 21*g*p.trace g := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    linarith only [mul_le_mul_of_nonneg_right hu hs,sq_nonneg (g*p.trace g)]
  have hd := p.clipped z hg.le (fun k _ => add_pos_of_nonneg_of_pos (p.rate_nonneg _) hg)
  linarith only [p.discrepancy z.toValid hb hh,hd,hv]

end Walk


end Squeezing.GraphEnergy.Clipped
