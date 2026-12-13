module

public import Quench.Potts.ArcWeights

/-!
# A common damping exponent for the two propagation arcs

When comparing products, take the largest normalized root among
both levels and both transfers. After reserving a short part of
each arc for the comparison error, a common power of this root
can be summed by heat trace estimates.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Arc

open Real Filter Topology

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {l : ℝ} {P : Bulk l}
  {n d m k b M : ℕ} {t u E R θ : ℝ}

theorem retained_lower (hd : 0 < d) (m : ℕ) :
    (m:ℝ) - (m:ℝ)/d - 6 ≤ retained d m := by
  have hl : ((m/d:ℕ):ℝ) ≤ (m:ℝ)/d := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self m d
  have hu : (m:ℝ) ≤ (retained d m:ℝ) + ((m/d:ℕ):ℝ) + 6 := by
    exact_mod_cast (show m ≤ retained d m + m/d + 6 by
      unfold retained
      rw [Nat.add_assoc]
      omega)
  linarith

theorem retained_exists (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ M : ℕ in atTop,
      ∀ m k : ℕ, m+k=M → ⌊θ*M⌋₊ ≤ retained d m + retained d k := by
  obtain ⟨d,hd⟩ := exists_nat_gt (1/(1-θ))
  have hp := (show 0 < 1/(1-θ) by have := sub_pos.mpr hθ';positivity).trans hd
  have hd' : 0 < d := by exact_mod_cast hp
  have hx : 0 < 1-θ - 1/(d:ℝ) := by
    rw [sub_pos,div_lt_iff₀ hp]
    exact (div_lt_iff₀ (sub_pos.mpr hθ')).mp hd |>.trans_eq (mul_comm _ _)
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hx
  refine ⟨d,hd',?_⟩
  filter_upwards [ht.eventually (eventually_gt_atTop 12)] with M hM
  intro m k he
  have he' : (m:ℝ)+k=M := by exact_mod_cast he
  have h₁ := add_le_add (retained_lower hd' m) (retained_lower hd' k)
  have h₂ : θ*M ≤ (retained d m : ℝ) + retained d k := by
    apply le_trans _ h₁
    rw [← he'] at hM ⊢
    simp only [div_eq_mul_inv] at hM ⊢
    linarith
  exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ θ*M)).trans h₂

theorem thermal_retained (hE : 0 ≤ E) (hy : exp (-E) ≤ R)
    (ht : 0 ≤ t) (ht' : |t-m| ≤ 3) (d : ℕ) :
    exp (-(t*E)) ≤ R^(retained d m) := by
  have hh : (retained d m:ℝ) ≤ t := by
    unfold retained
    rcases le_total m (m/d+6) with h|h
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
      exact ht
    rw [Nat.cast_sub h,Nat.cast_add,Nat.cast_ofNat]
    linarith [(abs_le.mp ht').1,Nat.cast_nonneg (α := ℝ) (m/d)]
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le hy _)
  rw [← exp_nat_mul,mul_neg,exp_le_exp]
  exact neg_le_neg (mul_le_mul_of_nonneg_right hh hE)

def pairCost (d m k : ℕ) := cost d / (1+m) + cost d / (1+k)

theorem pairCost_pos (d m k : ℕ) : 0 < pairCost d m k := by
  have := cost_pos d
  unfold pairCost
  positivity

theorem compare_product (D : Calibrated C P) (Ω : Vacuum (finRotate n) C)
    (L H : RowLine C (finRotate n)) (hn : 0 < n) (hd : 0 < d)
    (hm : m ≤ n) (hk : k ≤ n) (ht : 0 ≤ t) (ht' : |t-m| ≤ 3)
    (hu : 0 ≤ u) (hu' : |u-k| ≤ 3)
    (hx : L.square Ω l ≤ R) (hy : exp (-(L.gap Ω l)) ≤ R)
    (hz : H.square Ω l ≤ R) (hw : exp (-(H.gap Ω l)) ≤ R)
    (hR : R ≤ 1) (hb : b ≤ retained d m + retained d k) :
    |L.square Ω l ^ m * H.square Ω l ^ k -
      exp (-(t*L.gap Ω l)) * exp (-(u*H.gap Ω l))| ≤ pairCost d m k * R^b := by
  have hp := (exp_pos _).trans_le hy
  have h₁ := arc_bound D Ω L hn hd hm ht ht' hx hy
  have h₂ := arc_bound D Ω H hn hd hk hu hu' hz hw
  have h₃ := thermal_retained (L.gap_nonneg Ω D.ang D.acute) hy ht ht' d
  have h₄ := (pow_le_pow_left₀ (H.square_nonneg _ _) hz k).trans
    (pow_le_pow_of_le_one hp.le hR (show retained d k ≤ k from Nat.sub_le _ _))
  refine (abs_sub_le _ (exp (-(t*L.gap Ω l)) * H.square Ω l^k) _).trans ?_
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_pos (exp_pos _),
    abs_of_nonneg (pow_nonneg (H.square_nonneg _ _) _)]
  refine (add_le_add (mul_le_mul h₁ h₄ (pow_nonneg (H.square_nonneg _ _) _)
    ((abs_nonneg _).trans h₁)) (mul_le_mul h₃ h₂ (abs_nonneg _) (by positivity))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hR hb)
    (pairCost_pos _ _ _).le)
  rw [pow_add,pairCost]
  exact le_of_eq (by ring)

end Quench.Potts.Arc
