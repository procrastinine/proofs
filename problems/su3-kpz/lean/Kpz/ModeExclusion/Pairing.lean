import Kpz.ModeExclusion.ScalarIncrement

/-! # Static pair test at individual microscopic sites -/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}
open Kpz.LaxFamily Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Optical
open Kpz.Profile.Cut.Innovation

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n a s : ℕ}
  {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  (R : RectangleModule ι d a s) (ha₁ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)


lemma spin_past (q : Matrix (Fin d) (Fin d) ℂ) (h : x < y) :
    qv q x ∈ HL (Set.Iic (y-1)) :=
  HL_mono ((Iv_subset_Iic x 1).trans (Set.Iic_subset_Iic.2 (by omega))) (qv_mem x)

lemma fresh_one (q : Matrix (Fin d) (Fin d) ℂ) (x : ℤ) :
    fresh q x one = qv q x := by
  have aux (a : Lt d) : writeLetter x a one = ew (Finsupp.single x a) := by
    refine ext_coef fun z => ?_
    change (ew 0 : Word d → ℂ) (z - Finsupp.single x a) = _
    simp only [ew_apply,sub_eq_zero]
  apply ext_inner_right ℂ
  intro z
  rw [fresh,sum_inner,qv_singletons]
  simp_rw [inner_smul_left,aux,inner_ew_left]

lemma past_one (x : ℤ) : (one : Hs d) ∈ HL (Set.Iic (x-1)) := by
  intro z hz
  rw [Kpz.Setting.one,ew_apply,ite_eq_right]
  intro he
  simp [he,SuppIn] at hz

lemma increment_one_site (q : Matrix (Fin d) (Fin d) ℂ) (x : ℤ) (u : ℝ) :
    ⟪qv q x,increment hS R ha₁ ha u x⟫_ℂ = 0 := by
  rw [←fresh_one,increment,numerator,inner_smul_right,inner_sum,
    sum_eq_zero,mul_zero]
  intro b _
  rw [fresh_inner (past_one x) (past_support hS R ha₁ ha _ _ _),Kpz.Setting.one,
    inner_ew_left,past_zero hS R ha₁ ha (S.V.trace_T b),mul_zero]

include hS in
lemma gen_contract (hh : qᴴ = q) (ht : trace q = 0) (x : ℤ) :
    (∑ b, ⟪qv q x,qv (S.V.T b) x⟫_ℂ • S.V.T b) = ((2*(d:ℂ))⁻¹) • q := by
  conv_rhs => rhs;rw [hS.complete q ht]
  rw [Finset.smul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [site_pair,hh,ntr,Fintype.card_fin,trace_mul_comm,smul_smul]
  congr 1
  rw [mul_inv]
  ring

lemma increment_pair (hh : qᴴ = q) (ht : trace q = 0) (u : ℝ) (hxy : x < y) :
    ⟪fresh q y (qv q x),increment hS R ha₁ ha u y⟫_ℂ =
      (((chi q * rowVariance d a s / (2*d*rowDenom a s u^2)) *
        (1-1/rowDenom a s u)^(y-x-1).toNat:ℝ):ℂ) := by
  let B := pastLinear hS R ha₁ ha u y
  have he : (∑ b, ⟪qv q y,qv (S.V.T b) y⟫_ℂ • past hS R ha₁ ha (S.V.T b) u y) =
      ((2*(d:ℂ))⁻¹) • past hS R ha₁ ha q u y := by
    have h := congrArg B (gen_contract hS hh ht y)
    simp only [map_sum,map_smul] at h
    exact h
  rw [increment,numerator,inner_smul_right,inner_sum]
  simp_rw [fresh_inner (spin_past q hxy) (past_support hS R ha₁ ha _ _ _),←inner_smul_right]
  rw [←inner_sum,he,inner_smul_right,past_pair hS R ha₁ ha hh ht _ hxy]
  push_cast
  simp only [div_eq_mul_inv,mul_inv,←inv_pow]
  ring

lemma last_spin (ht : trace q = 0) (x : ℤ) : Last x (qv q x) := by
  rw [←fresh_one]
  exact last_fresh (past_one x) ht

lemma last_pair (ht : trace q = 0) (hxy : x < y) : Last y (fresh q y (qv q x)) :=
  last_fresh (spin_past q hxy) ht

end Kpz.ModeExclusion.Microscopic
