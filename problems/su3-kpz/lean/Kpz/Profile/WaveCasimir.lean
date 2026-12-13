import Kpz.Profile.WaveRapidity
import Kpz.LaxFamily.Create
import Kpz.LaxFamily.PermLax

/-!
# Casimir energies for the auxiliary representation

Throughout these estimates the generators in the defining representation
are normalized by Tr(tₐtᵦ) = δₐᵦ/2. The auxiliary Casimir is therefore half
of the Casimir computed with trace-orthonormal generators. We use the real
part of the unnormalized Hilbert–Schmidt pairing, so that the squared norm
is exactly the quantity in the sector transition formula.
-/
noncomputable section
open Matrix
open scoped Kronecker
namespace Kpz.Profile.Casimir

open Kpz.CurrentBound Kpz.LaxFamily

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {N d : ℕ} {S : Kpz.LaxFamily.Setting N d}

def pair (X Y : Matrix α α ℂ) : ℝ := (trace (Xᴴ*Y)).re

section Operations
variable (X Y Z : Matrix α α ℂ)

lemma pair_self : pair X X = hn X ^ 2 := (hn_sq X).symm

lemma pair_le : pair X Y ≤ hn X * hn Y := re_trace_le X Y

omit [DecidableEq α] in
lemma pair_symm : pair X Y = pair Y X := by
  unfold pair
  have h := Matrix.trace_conjTranspose (Xᴴ*Y)
  rw [conjTranspose_mul,conjTranspose_conjTranspose] at h
  rw [h]
  rfl

omit [DecidableEq α] in
lemma pair_add : pair X (Y+Z) = pair X Y + pair X Z := by
  simp only [pair,Matrix.mul_add,trace_add,Complex.add_re]

omit [DecidableEq α] in
lemma pair_sub : pair X (Y-Z) = pair X Y - pair X Z := by
  simp only [pair,Matrix.mul_sub,trace_sub,Complex.sub_re]

omit [DecidableEq α] in
lemma pair_smul (c : ℝ) : pair X ((c:ℂ) • Y) = c*pair X Y := by
  simp only [pair,Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul]

omit [DecidableEq α] in
lemma pair_add_left : pair (X+Y) Z = pair X Z + pair Y Z := by
  rw [pair_symm,pair_add,pair_symm Z X,pair_symm Z Y]

omit [DecidableEq α] in
lemma pair_sub_left : pair (X-Y) Z = pair X Z - pair Y Z := by
  rw [pair_symm,pair_sub,pair_symm Z X,pair_symm Z Y]

omit [DecidableEq α] in
lemma pair_smul_left (c : ℝ) : pair ((c:ℂ) • X) Y = c*pair X Y := by
  rw [pair_symm,pair_smul,pair_symm Y X]

omit [DecidableEq α] in
lemma pair_sum {β : Type*} [Fintype β] (F : β → Matrix α α ℂ) :
    pair X (∑ i, F i) = ∑ i, pair X (F i) := by
  simp only [pair,Matrix.mul_sum,trace_sum,Complex.re_sum]

omit [DecidableEq α] in
lemma pair_sum_left {β : Type*} [Fintype β] (F : β → Matrix α α ℂ) :
    pair (∑ i, F i) X = ∑ i, pair (F i) X := by
  rw [pair_symm,pair_sum]
  exact Finset.sum_congr rfl fun _ _ => pair_symm _ _

lemma pair_ad (h : Xᴴ = X) : pair (adM X Y) Z = pair Y (adM X Z) := by
  change (trace ((X*Y-Y*X)ᴴ*Z)).re = (trace (Yᴴ*(X*Z-Z*X))).re
  simp only [conjTranspose_sub,conjTranspose_mul,h,Matrix.sub_mul,Matrix.mul_sub,trace_sub]
  rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.trace_mul_comm X (Yᴴ * Z),Matrix.mul_assoc]

omit [DecidableEq α] in
lemma pair_left_mul (h : Xᴴ = X) : pair (X*Y) Z = pair Y (X*Z) := by
  unfold pair
  rw [conjTranspose_mul,h,Matrix.mul_assoc]

lemma ad_leibniz : adM X (Y*Z) = adM X Y * Z + Y * adM X Z := by
  simp only [adM_apply'']
  noncomm_ring

lemma ad_bracket : adM X (adM Y Z) - adM Y (adM X Z) = adM (X*Y-Y*X) Z := by
  simp only [adM_apply'']
  noncomm_ring

end Operations

variable (A : Rep S.𝔤 α)

lemma casimir_eq (Y : Matrix α α ℂ) :
    A.cas Y = ∑ a, adM (A.T a) (adM (A.T a) Y) := rfl

lemma casimir_form (X Y : Matrix α α ℂ) :
    pair X (A.cas Y) = ∑ a, pair (adM (A.T a) X) (adM (A.T a) Y) := by
  rw [casimir_eq,pair_sum]
  exact Finset.sum_congr rfl fun a _ => (pair_ad _ _ _ (A.herm a)).symm

lemma ad_comm_rep (a b : Fin N) (Y : Matrix α α ℂ) :
    adM (A.T a * A.T b - A.T b * A.T a) Y =
      Complex.I • ∑ e, (S.𝔤.f a b e : ℂ) • adM (A.T e) Y := by
  rw [A.comm]
  simp only [adM_apply'',Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_sum,Matrix.sum_mul,
    ← smul_sub,← Finset.sum_sub_distrib]

lemma casimir_ad (b : Fin N) (Y : Matrix α α ℂ) :
    A.cas (adM (A.T b) Y) = adM (A.T b) (A.cas Y) := by
  have he (a : Fin N) : adM (A.T a) (adM (A.T a) (adM (A.T b) Y)) -
      adM (A.T b) (adM (A.T a) (adM (A.T a) Y)) =
      Complex.I • ∑ e, (S.𝔤.f a b e : ℂ) •
        (adM (A.T a) (adM (A.T e) Y) + adM (A.T e) (adM (A.T a) Y)) := by
    calc
      _ = adM (A.T a) (adM (A.T a) (adM (A.T b) Y) - adM (A.T b) (adM (A.T a) Y)) +
          (adM (A.T a) (adM (A.T b) (adM (A.T a) Y)) -
            adM (A.T b) (adM (A.T a) (adM (A.T a) Y))) := by rw [map_sub]; abel
      _ = _ := by
        rw [ad_bracket,ad_bracket,ad_comm_rep,ad_comm_rep]
        simp only [map_smul,map_sum,smul_add,Finset.sum_add_distrib]
  rw [← sub_eq_zero,casimir_eq,casimir_eq,map_sum,← Finset.sum_sub_distrib]
  simp_rw [he,← Finset.smul_sum]
  have h : ∑ a, ∑ e, (S.𝔤.f a b e : ℂ) •
      (adM (A.T a) (adM (A.T e) Y) + adM (A.T e) (adM (A.T a) Y)) = 0 := by
    let f (a e : Fin N) := (S.𝔤.f a b e : ℂ) •
      (adM (A.T a) (adM (A.T e) Y) + adM (A.T e) (adM (A.T a) Y))
    have hs : ∑ a, ∑ e, f a e = -(∑ a, ∑ e, f a e) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold f
      have hf : S.𝔤.f a b e = -S.𝔤.f e b a :=
        (S.𝔤.f_cyc a b e).symm.trans (S.𝔤.f_anti e b a)
      rw [hf,Complex.ofReal_neg,neg_smul,add_comm]
    rw [← add_eq_zero_iff_eq_neg,← two_smul ℂ] at hs
    exact (smul_eq_zero.mp hs).resolve_left two_ne_zero
  rw [h,smul_zero]

lemma energy {Y : Matrix α α ℂ} {c : ℝ} (hc : A.cas Y = (c:ℂ) • Y) :
    ∑ a, hn (adM (A.T a) Y)^2 = c * hn Y ^ 2 := by
  have h := casimir_form A Y Y
  simp only [hc,pair_smul,pair_self] at h
  exact h.symm

lemma second_energy {Y : Matrix α α ℂ} {c : ℝ} (hc : A.cas Y = (c:ℂ) • Y) :
    ∑ b, ∑ a, hn (adM (A.T a) (adM (A.T b) Y))^2 = c^2 * hn Y ^ 2 := by
  have he (b : Fin N) : A.cas (adM (A.T b) Y) = (c:ℂ) • adM (A.T b) Y := by
    rw [casimir_ad,hc,map_smul]
  simp_rw [fun b => energy A (he b)]
  rw [← Finset.mul_sum,energy A hc,pow_two c,mul_assoc]

end Kpz.Profile.Casimir
