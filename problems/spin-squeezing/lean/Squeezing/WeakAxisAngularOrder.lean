module

public import Squeezing.WeakAxisAngularBonds
public import Squeezing.GraphEnergyTorusMass

@[expose] public section

/-!
# An ordering with uniformly short steps on each periodic cube
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} {g c h t a : ℝ} {v w : Space N}

namespace Angular
open Pairs GraphSpin GraphSpin.Angle GraphEnergy.Sharp
open GibbsSymmetry (mul_scalar scalar_mul)
open GraphEnergy.Gaussian.Balance (site_next site_injective)
open GraphEnergy.Gaussian.Balance.Packet
  (C C_commute C_star C_idem C_charge P_star P_C Ladders ladders)
local notation "chargeAt" => GraphEnergy.Gaussian.Balance.site
variable {W : Mat N} {i j k l r : ℕ} {H T K : Op N} {q : ℝ}


open Torus (Point site_count profile profile_symm profile_rows profile_hollow profile_apply
  weight_nonneg mass_pos mass_fast fastConstant fast_pos)
variable {D L n : ℕ} [NeZero L] {α : ℝ}

/-- Consecutive labels in base L change each coordinate by zero or one
on the torus, including at a carry. -/
def ordering (e : Fin N ≃ Point D L) : Fin N ≃ Fin N :=
  ((finCongr (site_count e)).trans finFunctionFinEquiv.symm).trans e.symm

omit [NeZero L] in
theorem digit (e : Fin N ≃ Point D L) (x : Fin N) (j : Fin D) :
    (e (ordering e x) j).val = x.val / L^j.val % L := by
  rw [ordering,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

omit [NeZero L] in
theorem quotient_step (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a+1)/b = a/b ∨ (a+1)/b = a/b + 1 := by
  have hlo : a/b ≤ (a+1)/b := Nat.div_le_div_right (by omega)
  have hhi : (a+1)/b ≤ (a+b)/b := Nat.div_le_div_right (by omega)
  rw [Nat.add_div_right _ hb] at hhi
  omega

theorem digit_step (e : Fin (r+1) ≃ Point D L) (hL : 2 ≤ L) (x : Fin r) (j : Fin D) :
    e (ordering e x.succ) j = e (ordering e x.castSucc) j ∨
    e (ordering e x.succ) j = e (ordering e x.castSucc) j + 1 := by
  rw [Fin.ext_iff,Fin.ext_iff,Fin.val_add,digit,digit,Fin.val_succ,Fin.val_castSucc,
    show (1:Fin L).val = 1 from Nat.mod_eq_of_lt hL,Nat.mod_add_mod]
  rcases quotient_step x.val (show 0 < L^j.val by positivity) with h|h
  · exact Or.inl (congrArg (fun i => i%L) h)
  exact Or.inr (congrArg (fun i => i%L) h)

theorem distance_step (e : Fin (r+1) ≃ Point D L) (hd : 0 < D) (hL : 2 ≤ L) (x : Fin r) :
    Torus.radius (e (ordering e x.castSucc) - e (ordering e x.succ)) ≤ D := by
  rw [←Torus.radius_neg,neg_sub,Torus.radius,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have hh (j : Fin D) :
      (Torus.step ((e (ordering e x.succ) - e (ordering e x.castSucc)) j):ℝ)^2 ≤ 1 := by
    rw [Pi.sub_apply]
    rcases digit_step e hL x j with h|h
    · rw [h,sub_self,Torus.step,Fin.val_zero,min_eq_left (Nat.zero_le _)]
      norm_num
    rw [h,add_sub_cancel_left,Torus.step,show (1:Fin L).val = 1 from Nat.mod_eq_of_lt hL,
      min_eq_left (by omega)]
    norm_num
  refine (sum_le_sum (s:=univ) (fun i _ => hh i)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact le_self_pow₀ (by exact_mod_cast hd) (by decide)

def pathConstant (D : ℕ) (α : ℝ) := 2*fastConstant D α / (D:ℝ)^(-α)

omit [NeZero L] in
theorem pathConstant_pos (hd : 0 < D) (ha : (D:ℝ) < α) :
    0 < pathConstant D α := by
  have := fast_pos ha
  unfold pathConstant
  positivity

theorem ordered_bond (e : Fin (r+1) ≃ Point D L) (hd : 0 < D) (hL : 2 ≤ L)
    (ha : (D:ℝ) < α) (x : Fin r) :
    1 ≤ pathConstant D α * ((1/2:ℝ) • profile e α)
      (ordering e x.castSucc) (ordering e x.succ) := by
  have hp := (Nat.cast_nonneg (α:=ℝ) D).trans ha.le
  have hne : e (ordering e x.castSucc) - e (ordering e x.succ) ≠ 0 := by
    rw [sub_ne_zero]
    intro he
    have hx := (ordering e).injective (e.injective he)
    have hh := congrArg Fin.val hx
    simp at hh
  have hx := Real.rpow_le_rpow_of_nonpos
    (zero_lt_one.trans_le (Torus.radius_lower hne)) (distance_step e hd hL x) (neg_nonpos.mpr hp)
  have hf := fast_pos ha
  have hm := mass_pos hd hL hp
  have hw := mul_le_mul (mass_fast L ha) hx (by positivity) hf.le
  rw [pathConstant,Matrix.smul_apply,smul_eq_mul,profile_apply,Torus.weight,ite_eq_right hne]
  field_simp
  linarith only [hw]

theorem torus_graph (e : Fin (n+2) ≃ Point D L) (hd : 0 < D) (hL : 2 ≤ L)
    (ha : (D:ℝ) < α) :
    Graph (pairExchange ((1/2:ℝ) • profile e α)) ((1/2:ℝ) • profile e α)
      (1/2) (pathConstant D α+1) := by
  have hp := (Nat.cast_nonneg (α:=ℝ) D).trans ha.le
  refine graph_of_rows (ordering e) ?_ ((profile_symm e α).smul _) ?_ (by norm_num)
    (by norm_num) ?_ (pathConstant_pos hd ha).le (ordered_bond e hd hL ha)
  · intro i j
    rw [Matrix.smul_apply,smul_eq_mul,profile_apply]
    exact mul_nonneg (by norm_num) (div_nonneg (weight_nonneg _ _) (mass_pos hd hL hp).le)
  · intro i
    rw [Matrix.smul_apply,profile_hollow,smul_zero]
  intro i
  simp only [Matrix.smul_apply,smul_eq_mul,←mul_sum,profile_rows e hd hL hp,mul_one]


omit [NeZero L] in
theorem pathConstant_large (hd : 0 < D) (ha : (D:ℝ) < α) :
    1 ≤ (pathConstant D α+1)*(1/2) := by
  have hh := sub_pos.mpr (Torus.ratio_below ha)
  have hu : 1 ≤ fastConstant D α := by
    unfold fastConstant
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (le_add_of_nonneg_right (by positivity))
  have he : (D:ℝ)^(-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast hd) (neg_nonpos.mpr ((Nat.cast_nonneg _).trans ha.le))
  have hl : 1 ≤ pathConstant D α := by
    rw [pathConstant,le_div_iff₀ (by positivity)]
    linarith only [hu,he]
  linarith only [hl]

end Angular
end Squeezing.WeakAxis
