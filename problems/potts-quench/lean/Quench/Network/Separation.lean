module

public import Quench.Network.Strict
public import Quench.Network.EndAsymptotic

/-!
# An explicit separation of every nonconstant neutral level from the first gap
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Network.Ground

open scoped Classical
open Potts Matrix Filter Topology

variable {J E C : Type*} [Fintype J] [DecidableEq J] [Fintype E] [Fintype C] [DecidableEq C]
    {P : Network J E} {σ : C → ℝ}
variable [AddCommGroup C] (Ω : Ground P C) {y : (J → C) → ℝ} {e : ℝ}

private theorem compare {a d u w x y : ℝ} {n : ℕ} (hd : 0 < d) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (h : a*|x| ≤ u*w^n*(y/d)) (ha : 0 ≤ a) {b e f K : ℝ}
    (he : y ≤ K*Real.exp (n*(b-f))) :
    a*(x*(d/Real.exp (n*(b-e)))) ≤ u*K*(w/Real.exp (f-e))^n := by
  have h₁ := mul_le_mul_of_nonneg_left (le_abs_self x) ha
  have hh := h.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he hd.le)
    (mul_nonneg hu (pow_nonneg hw n)))
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (h₁.trans hh) (by positivity :
    0 ≤ d / Real.exp (n*(b-e)))).trans_eq ?_
  rw [div_pow,← Real.exp_nat_mul,show (n:ℝ)*(b-e) = n*(b-f)+n*(f-e) by ring,Real.exp_add]
  field_simp

/-- For any nonzero neutral eigenvector at energy e above the ground state,
exp(E₁−e) is bounded by the explicit failure probability of one slab. -/
theorem First.separation (L : Ω.First σ) (hc : P.Connected) (hp : ∀ j, 0 < P.field j)
    (hq : 2 ≤ q C) (hσ : ∑ a, σ a = 0) (hσ₀ : σ ≠ 0)
    (hy : y ≠ 0) (he : P.H C *ᵥ y = e • y) (h : Ω.energy < e)
    (hi : ∀ a b, y (fun i => a i + b) = y a) :
    Real.exp (L.level-e) ≤ 1-Slab.reset P C := by
  let A := ∑ a, |y a|
  have ha : 0 ≤ A := sum_nonneg fun _ _ => abs_nonneg _
  have hf (a) : |y a| ≤ A := single_le_sum (f := fun b => |y b|) (fun _ _ => abs_nonneg _) (mem_univ a)
  let D := (2 + 2 * (Fintype.card J : ℝ) * Fintype.card J) * A * A
  let V := @magnetization J C _ σ
  obtain ⟨K,hK,hb⟩ := L.form Ω hp hq hσ hσ₀ V (Ω.centered hp hσ)
  have hw := sub_nonneg.mpr (Slab.reset_le P C)
  by_contra! hh
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hw (Real.exp_pos (L.level-e)).le) ((div_lt_one (Real.exp_pos _)).mpr hh)
  have hv := variance_pos hσ₀
  have he' := (Ω.cov_leading hp he h).const_mul (spinVariance σ)
  have hb' := ht.const_mul (D*K)
  rw [mul_zero] at hb'
  refine (not_le_of_gt (mul_pos hv (Heat.norm_pos hy))) (le_of_tendsto_of_tendsto he' hb' ?_)
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hs := Slab.strict hc hq Ω.energy hm hσ hi ha ha hf hf
  exact compare (Slab.norm_pos P C Ω.energy (Nat.cast_nonneg m))
    (show 0 ≤ D by unfold D; positivity) hw hs hv.le (hb m (Nat.cast_nonneg m))

theorem First.neutral_lt (L : Ω.First σ) (hc : P.Connected) (hp : ∀ j, 0 < P.field j)
    (hq : 2 ≤ q C) (hσ : ∑ a, σ a = 0) (hσ₀ : σ ≠ 0)
    (hy : y ≠ 0) (he : P.H C *ᵥ y = e • y) (h : Ω.energy < e)
    (hi : ∀ a b, y (fun i => a i + b) = y a) :
    L.level < e := by
  have hb := L.separation Ω hc hp hq hσ hσ₀ hy he h hi
  exact sub_neg.mp (Real.exp_lt_one_iff.mp (hb.trans_lt (sub_lt_self _ (Slab.reset_pos P C))))

end Quench.FK.Network.Ground
end
