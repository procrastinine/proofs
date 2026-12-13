module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

/-!
# Summable power laws on finite metric spaces of polynomial growth
-/

noncomputable section
namespace Squeezing.WaveLocalization
open Finset

variable {ι : Type*} [PseudoMetricSpace ι]
variable {C d s R σ δ r K : ℝ}

/-- All balls obey a common polynomial cardinality bound.
A pseudometric allows several coordinates at the same site. -/
structure Growth (ι : Type*) [Fintype ι] [PseudoMetricSpace ι] (C d : ℝ) : Prop where
  constant : 0 ≤ C
  degree : 0 ≤ d
  balls : ∀ (x : ι) (R : ℝ), 0 ≤ R →
    ((univ.filter fun i => dist i x < R).card:ℝ) ≤ C*(1+R)^d

def radius (R : ℝ) (x i : ι) := max R (dist i x)

theorem radius_ge (R : ℝ) (x i : ι) : R ≤ radius R x i := le_max_left _ _

theorem radius_pos (hR : 1 ≤ R) (x i : ι) : 0 < radius R x i :=
  one_pos.trans_le (hR.trans (radius_ge _ _ _))

theorem radius_dist (R : ℝ) (x i j : ι) :
    radius R x i ≤ radius R x j + dist i j := by
  apply max_le
  · exact (radius_ge _ _ _).trans (le_add_of_nonneg_right dist_nonneg)
  rw [add_comm]
  exact (dist_triangle i j x).trans (add_le_add le_rfl (le_max_right _ _))

theorem radius_symm (R : ℝ) (x i : ι) : radius R x i = radius R i x := by
  rw [radius,radius,dist_comm]

def volume (C d s : ℝ) := C*3^d / (1-2^(d-s))

theorem factor_pos (h : d < s) : 0 < 1-(2:ℝ)^(d-s) :=
  sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr h))

theorem volume_nonneg (hc : 0 ≤ C) (h : d < s) : 0 ≤ volume C d s :=
  div_nonneg (by positivity) (factor_pos h).le

theorem volume_step (h : d < s) (hR : 1 ≤ R) :
    C*(3*R)^d*R^(-s) + volume C d s*(2*R)^(d-s) = volume C d s*R^(d-s) := by
  have hR' := one_pos.trans_le hR
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hR'.le,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hR'.le]
  have he : R^d * R^(-s) = R^(d-s) := by rw [←Real.rpow_add hR',sub_eq_add_neg]
  have hv : volume C d s*(1-2^(d-s)) = C*3^d :=
    div_mul_cancel₀ _ (factor_pos h).ne'
  linear_combination C*3^d * he - R^(d-s) * hv

variable [Fintype ι]

namespace Growth
variable (g : Growth ι C d)
include g

theorem near (x : ι) (hR : 1 ≤ R) (s : ℝ) :
    ∑ i, (if dist i x < 2*R then R^(-s) else 0) ≤ C*(3*R)^d*R^(-s) := by
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  have hr := one_pos.trans_le hR
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (g.balls _ _ (by positivity)).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by linarith only [hR]) g.degree) g.constant)

theorem truncated (x : ι) (hs : d < s) (k : ℕ) (hR : 1 ≤ R) :
    ∑ i, (if dist i x < 2^k*R then (radius R x i)^(-s) else 0) ≤
      volume C d s*R^(d-s) := by
  induction k generalizing R with
  | zero =>
    have hr := one_pos.trans_le hR
    rw [←volume_step hs hR,pow_zero,one_mul]
    apply le_add_of_le_of_nonneg _ (mul_nonneg (volume_nonneg g.constant hs) (by positivity))
    apply le_trans _ (g.near x hR s)
    exact sum_le_sum fun i _ => by
      by_cases hi : dist i x < R
      · rw [ite_eq_left hi,ite_eq_left (by linarith only [hi,hr]),radius,max_eq_left hi.le]
      rw [ite_eq_right hi]
      split <;> positivity
  | succ k ih =>
    have hr := one_pos.trans_le hR
    have hsa := g.degree.trans hs.le
    rw [←volume_step hs hR,pow_succ,mul_assoc]
    apply le_trans _ (add_le_add (g.near x hR s) (ih (R:=2*R) (by linarith only [hR])))
    rw [←sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    split
    · next _ =>
        by_cases hx : dist i x < 2*R
        · rw [ite_eq_left hx]
          apply le_add_of_le_of_nonneg _ (by have := radius_pos (R:=2*R) (by linarith) x i; positivity)
          exact Real.rpow_le_rpow_of_nonpos hr (radius_ge _ _ _) (neg_nonpos.mpr hsa)
        rw [ite_eq_right hx,zero_add,radius,radius,max_eq_right (le_of_not_gt hx),
          max_eq_right (by linarith only [le_of_not_gt hx,hr])]
    rw [add_zero]
    split <;> positivity

theorem sum (x : ι) (hs : d < s) (hR : 1 ≤ R) :
    ∑ i, (radius R x i)^(-s) ≤ volume C d s*R^(d-s) := by
  obtain ⟨B,hB⟩ := Set.finite_range (fun i => dist i x) |>.bddAbove
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt B (by norm_num : (1:ℝ)<2)
  have hh (i : ι) : dist i x < 2^k*R :=
    (lt_of_le_of_lt (hB (Set.mem_range_self i)) hk).trans_le
      (le_mul_of_one_le_right (by positivity) hR)
  simpa only [hh,ite_true] using g.truncated x hs k hR

theorem unit_sum (x : ι) (hs : d < s) :
    ∑ i, (radius 1 x i)^(-s) ≤ volume C d s := by
  simpa only [Real.one_rpow,mul_one] using g.sum x hs le_rfl

end Growth

end Squeezing.WaveLocalization
