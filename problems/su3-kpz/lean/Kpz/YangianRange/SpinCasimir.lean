import Kpz.YangianRange.PairCasimir

/-!
# Casimir identities for spin probes

An infinitesimal symmetry with vanishing Casimir is scalar.
A linear probe whose commutator is symmetric in the two arguments
therefore has zero commutator with every spin.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

namespace Tensor

variable {X Y : One d} {M : Module.End ℂ (One d)}

omit [NeZero d] in
lemma cas_apply (V : Rep G (Fin d)) (X : One d) :
    V.cas X = ∑ i, adM (V.T i) (adM (V.T i) X) := rfl

def action (M : Module.End ℂ (One d)) : Pairing d (One d) where
  toFun X := (adM X).comp M
  map_add' X Y := by ext1 Z; simp only [LinearMap.add_apply,LinearMap.comp_apply,ad_apply,
    Matrix.add_mul,Matrix.mul_add]; abel
  map_smul' z X := by ext1 Z; simp only [LinearMap.smul_apply,LinearMap.comp_apply,ad_apply,
    Matrix.smul_mul,Matrix.mul_smul,smul_sub,RingHom.id_apply]

omit [NeZero d] in
lemma action_apply (M : Module.End ℂ (One d)) (X Y : One d) :
    action M X Y = adM X (M Y) := rfl

omit [NeZero d] in
lemma cross (M : Module.End ℂ (One d)) (hx : X ∈ lieImage V) :
    (∑ i, adM (adM (V.T i) X) (M (V.T i))) =
      -∑ i, adM (V.T i) (M (adM (V.T i) X)) := by
  simpa only [insertSpin_apply, LinearMap.flip_apply, action_apply] using
    insertSpin_skew (action M) hx

omit [NeZero d] in
lemma cas_ad (hx : X ∈ lieImage V) (Y : One d) :
    V.cas (adM X Y) = adM X (V.cas Y) := by
  have hc : (∑ i, adM (adM (V.T i) X) (adM (V.T i) Y)) =
      -∑ i, adM (V.T i) (adM (adM (V.T i) X) Y) := by
    simpa only [ad_skew Y, map_neg, Finset.sum_neg_distrib, neg_neg] using
      congrArg Neg.neg (cross (adM Y) hx)
  rw [cas_apply,cas_apply,map_sum]
  have hh (i : Fin N) :
      adM (V.T i) (adM (V.T i) (adM X Y)) =
        adM (V.T i) (adM (adM (V.T i) X) Y) + (adM (adM (V.T i) X) (adM (V.T i) Y) +
         adM X (adM (V.T i) (adM (V.T i) Y))) := by
    rw [ad_derivation (V.T i) X Y,map_add,ad_derivation (V.T i) X]
  simp only [hh,Finset.sum_add_distrib,hc,← add_assoc,add_neg_cancel,zero_add]

omit [NeZero d] in
lemma cas_norm (V : Rep G (Fin d)) (X : One d) :
    (ntr (Xᴴ * V.cas X)).re =
      ∑ i, (ntr ((adM (V.T i) X)ᴴ * adM (V.T i) X)).re := by
  rw [cas_apply,Finset.mul_sum,ntr_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (adM (V.T i) X)ᴴ = -adM (V.T i) Xᴴ by
      rw [ad_apply,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,V.herm,ad_apply,neg_sub],
    Matrix.neg_mul,← zero_sub,ntr_sub,ntr_zero,ntr_ad,zero_sub,neg_neg]

omit [NeZero d] in
lemma central_of_cas (he : V.cas X = 0) {Y : One d} (hy : Y ∈ lieImage V) : adM Y X = 0 := by
  have hh := cas_norm V X
  rw [he,Matrix.mul_zero,ntr_zero,Complex.zero_re] at hh
  have h (i : Fin N) : adM (V.T i) X = 0 :=
    eq_zero_of_re_ntr_conjTranspose_mul_self _ ((Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => re_ntr_conjTranspose_mul_self_nonneg _)).mp hh.symm i (mem_univ _)).le
  obtain ⟨v,rfl⟩ := hy
  simp only [Rep.lc_apply,ad_sum_left,ad_smul_left,h,smul_zero,Finset.sum_const_zero]

omit [NeZero d] in
lemma cas_negative (he : V.cas X = -(G.Cadj:ℂ) • X) : X = 0 := by
  by_contra hn
  have hh := cas_norm V X
  rw [he,Matrix.mul_smul,ntr_smul,neg_mul,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] at hh
  exact (not_lt_of_ge (Finset.sum_nonneg (s:=univ) (fun i _ =>
    re_ntr_conjTranspose_mul_self_nonneg (adM (V.T i) X)))) (hh ▸
      neg_neg_of_pos (mul_pos G.Cadj_pos (re_ntr_conjTranspose_mul_self_pos _ hn)))


omit [NeZero d] in
lemma twice {A : One d} (h : A = -A) : A = 0 := by
  have h2 : (2 : ℂ) • A = 0 := (two_smul ℂ A).trans (eq_neg_iff_add_eq_zero.mp h)
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

omit [NeZero d] in
lemma symmetric_zero (hm : ∀ A ∈ lieImage V, ∀ B ∈ lieImage V,
    adM A (M B) = adM B (M A))
    (hx : X ∈ lieImage V) (hy : Y ∈ lieImage V) : adM Y (M X) = 0 := by
  let S := ∑ i, adM (V.T i) (M (V.T i))
  have hd (A : One d) (ha : A ∈ lieImage V) : V.cas (M A) = adM A S := by
    have hz : (∑ i, adM (adM (V.T i) A) (M (V.T i))) = 0 := by
      have hh := cross M ha
      have hi (i : Fin N) := hm (V.T i) (spin_mem V i) _ (lieImage_ad (spin_mem V i) ha)
      simp only [hi] at hh
      exact twice hh
    calc
      _ = ∑ i, (adM (adM (V.T i) A) (M (V.T i)) +
          adM A (adM (V.T i) (M (V.T i)))) := by
        rw [cas_apply]
        exact Finset.sum_congr rfl fun i _ => by
          rw [hm _ (spin_mem V i) A ha,ad_derivation]
      _ = _ := by rw [Finset.sum_add_distrib,hz,zero_add,← map_sum]
  have he (A : One d) (ha : A ∈ lieImage V) (B : One d) (hb : B ∈ lieImage V) :
      adM (adM A B) S = 0 := by
    rw [ad_bracket,← hd _ hb,← hd _ ha,← cas_ad ha,← cas_ad hb,hm A ha B hb,sub_self]
  apply central_of_cas (V:=V) _ hy
  rw [hd X hx]
  have hc := congrArg (fun B => adM B S) (casimir hx)
  rw [ad_sum_left,ad_smul_left] at hc
  simp only [fun i => he _ (spin_mem V i) _ (lieImage_ad (spin_mem V i) hx),
      Finset.sum_const_zero] at hc
  exact (smul_eq_zero.mp hc.symm).resolve_left (Complex.ofReal_ne_zero.mpr G.Cadj_pos.ne')

omit [NeZero d] in
lemma skew_zero (hm : ∀ A ∈ lieImage V, ∀ B ∈ lieImage V,
    adM A (M B) = -adM B (M A))
    (hc : V.cas (M X) + (G.Cadj : ℂ) • M X -
      (2:ℂ) • (∑ i, adM (V.T i) (M (adM (V.T i) X))) =
      ((2:ℂ)*G.Cadj) • M X)
    (hx : X ∈ lieImage V) : M X = 0 := by
  have h (i : Fin N) : adM (V.T i) (adM (V.T i) (M X)) =
      -adM (adM (V.T i) X) (M (V.T i)) := by
    have hz := twice (hm _ (spin_mem V i) _ (spin_mem V i))
    rw [hm _ (spin_mem V i) X hx,map_neg,ad_derivation,hz,map_zero,add_zero]
  have he : V.cas (M X) = ∑ i, adM (V.T i) (M (adM (V.T i) X)) := by
    simp only [cas_apply,h,Finset.sum_neg_distrib,cross M hx,neg_neg]
  rw [← he,mul_smul,two_smul,two_smul] at hc
  apply cas_negative (V:=V)
  rw [neg_smul]
  linear_combination (norm := abel) -hc

omit [NeZero d] in
lemma matched_zero (P : Module.End ℂ (One d))
    (hm : ∀ A ∈ lieImage V, ∀ B ∈ lieImage V, adM A (M B) = -adM B (P A))
    (hc : V.cas (M X) + (G.Cadj : ℂ) • M X -
      (2:ℂ) • (∑ i, adM (V.T i) (M (adM (V.T i) X))) =
      ((2:ℂ)*G.Cadj) • M X)
    (hx : X ∈ lieImage V) : M X = 0 := by
  have hs (A : One d) (ha : A ∈ lieImage V) (B : One d) (hb : B ∈ lieImage V) :
      adM A ((M - P) B) = adM B ((M - P) A) := by
    rw [LinearMap.sub_apply,LinearMap.sub_apply,map_sub,map_sub,hm A ha B hb,hm B hb A ha]
    abel
  refine skew_zero ?_ hc hx
  intro A ha B hb
  have hz := symmetric_zero hs ha hb
  rw [LinearMap.sub_apply,map_sub,sub_eq_zero] at hz
  rw [hm A ha B hb,hz]

end Tensor
end Kpz.Yangian.Range
