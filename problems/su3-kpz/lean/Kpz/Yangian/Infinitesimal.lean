import Kpz.Yangian.MovingSpin
import Kpz.Yangian.Differentiated

/-!
# Varying one of the two physical rapidities

The difference of the two derivatives is the boundary term in
the Sutherland relation. Its inhomogeneous intertwining equation
has the same source as the commutator of a passing bond.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.CurrentBound
open scoped Kronecker Matrix.Norms.Operator

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : Rep G ι} {V : Rep G (Fin d)}

namespace Coincident



section Matrix

variable {α : Type*} [Fintype α] [DecidableEq α]
    {P : ℝ → Mat α} {D : Mat α}

/-- Differentiate a moving passage with one physical spin shifted. -/
theorem variation (hd : HasDerivAt P D 0) (S X Y T : Mat α)
    (hs : ∀ e, Commute (P e) S)
    (hi : ∀ e, P e * (X - (e : ℂ) • T) = (Y - (e : ℂ) • T) * P e) :
    Commute D S ∧ D * X - Y * D = P 0 * T - T * P 0 := by
  constructor
  · have hl := hd.mul_const S
    rw [show (fun e => P e * S) = (fun e => S * P e) from funext fun e => (hs e).eq] at hl
    exact hl.unique (hd.const_mul S)
  have ht : HasDerivAt (fun e : ℝ => (e : ℂ) • T) T 0 := by
    simp only [Complex.coe_smul]
    have h := (hasDerivAt_id' (0:ℝ)).smul_const T
    simp only [one_smul] at h
    exact h
  have left := hd.fun_mul ((hasDerivAt_const (0:ℝ) X).sub ht)
  have right := ((hasDerivAt_const (0:ℝ) Y).sub ht).fun_mul hd
  have he : (fun e : ℝ => P e * (X - (e : ℂ) • T)) =
      (fun e : ℝ => (Y - (e : ℂ) • T) * P e) := funext hi
  simp only [Pi.sub_apply] at left right
  rw [he] at left
  have hu := left.unique right
  simp only [Complex.ofReal_zero,zero_smul,zero_sub,sub_zero,neg_mul,mul_neg] at hu
  linear_combination (norm := abel) hu

/-- A second solution with the same source, obtained by taking a
commutator with the physical bond. -/
theorem commutator {X Y H T P : Mat α} {σ : ℝ} (hi : P * X = Y * P)
    (hx : adM H X = (-Complex.I*(σ:ℂ)/2) • T)
    (hy : adM H Y = (-Complex.I*(σ:ℂ)/2) • T) :
    (Complex.I • adM H P) * X - Y * (Complex.I • adM H P) =
      ((σ:ℂ)/2) • (T * P - P * T) := by
  have he : adM H P * X - Y * adM H P = adM H Y * P - P * adM H X := by
    rw [sub_eq_sub_iff_add_eq_add, ← ad_mul, hi, ad_mul]
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, he, hy, hx, smul_mul_assoc, mul_smul_comm,
    ← smul_sub, smul_smul]
  congr 1
  linear_combination -(σ:ℂ)/2 * Complex.I_mul_I

lemma cancel_source {H S X Y M T W : Mat α} {σ : ℝ}
    (hp : Commute M S) (hi : M * X = Y * M)
    (hh : Commute H S) (hx : adM H X = (-Complex.I*(σ:ℂ)/2) • T)
    (hy : adM H Y = (-Complex.I*(σ:ℂ)/2) • T)
    (hw : Commute W S) (hd : W * X - Y * W = T * M - M * T) :
    let Z := Complex.I • adM H M - ((σ:ℂ)/2) • W
    adM S Z = 0 ∧ Z * X = Y * Z := by
  have hb := commutator hi hx hy
  constructor
  · have hf : Commute (adM H M) S := (hh.mul_left hp).sub_left (hp.mul_left hh)
    exact ad_eq_zero (((hf.smul_left Complex.I).sub_left (hw.smul_left _)).symm.eq)
  · rw [sub_mul, mul_sub, sub_eq_sub_iff_sub_eq_sub, smul_mul_assoc ((σ:ℂ)/2),
      mul_smul_comm ((σ:ℂ)/2) Y, ← smul_sub, hd]
    exact hb

end Matrix

variable {U : ℝ → PairM ι (Fin d)} {u : ℝ} {D : PairM ι (Fin d)}

def product (M N : PairM ι (Fin d)) : TripleM ι (Fin d) (Fin d) :=
  emb13 M * emb12 N

lemma product_shift (hd : HasDerivAt U D u) :
    HasDerivAt (fun e => product (U (u+e)) (U (u-e))) (product D (U u) - product (U u) D)
      (0 : ℝ) := by
  have hr : HasDerivAt (fun s => U (u+s)) D (0 : ℝ) := by
    have h := hd.scomp_of_eq (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add u) (by simp)
    simp only [one_smul, Function.comp_def] at h
    exact h
  have hl : HasDerivAt (fun s => U (u-s)) (-D) (0 : ℝ) := by
    have h := hd.scomp_of_eq (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_sub u) (by simp)
    simp only [neg_smul, one_smul, Function.comp_def] at h
    exact h
  have h := (map_deriv (emb13Hom ι (Fin d) (Fin d)) hr).fun_mul
    (map_deriv (emb12Hom ι (Fin d) (Fin d)) hl)
  simp only [map_neg, mul_neg, ← sub_eq_add_neg, emb12Hom_apply, emb13Hom_apply,
    add_zero, sub_zero] at h
  exact h

theorem shifted (hg : ∀ s, GateAt A V s (U s)) (hd : HasDerivAt U D u) (a : Fin N) :
    let P := product (U u) (U u)
    let M := product D (U u) - product (U u) D
    let X := before A V a + (u : ℂ) • leg₁ A a
    let Y := after A V a + (u : ℂ) • leg₁ A a
    let T := (leg₂ V a - leg₃ V a : TripleM ι (Fin d) (Fin d))
    Commute M (spinTotal A V V a) ∧ M * X - Y * M = T * P - P * T := by
  have he (e : ℝ) := passage (u := u) (v := e) (w := -e) (hg (u-e)) (hg (u-(-e))) a
  have hp (e : ℝ) (Z : TripleM ι (Fin d) (Fin d)) :
      spinLinear A V V u e (-e) a + Z =
        Z + (u : ℂ) • leg₁ A a - (e : ℂ) • (leg₃ V a - leg₂ V a) := by
    rw [spinLinear, Complex.ofReal_neg, neg_smul, smul_sub]
    abel
  simp only [sub_neg_eq_add, hp] at he
  have h := variation (product_shift hd) (spinTotal A V V a) (before A V a + (u:ℂ) • leg₁ A a)
    (after A V a + (u:ℂ) • leg₁ A a) (leg₃ V a - leg₂ V a) (fun e => (he e).1)
    (fun e => (he e).2)
  simp only [add_zero, sub_zero] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rw [mul_sub, sub_mul, sub_mul, mul_sub]
  abel

def remainder (h : Two d) (σ : ℝ) (M D : PairM ι (Fin d)) : TripleM ι (Fin d) (Fin d) :=
  Complex.I • adM (emb23 h) (product M M) - ((σ:ℂ)/2) • (product D M - product M D)

theorem remainder_equations (hg : ∀ s, GateAt A V s (U s)) (hd : HasDerivAt U D u)
    {h : Two d} {σ : ℝ} (hi : Invariant V h) (a : Fin N) (ht : Test V h σ (V.T a)) :
    let M := remainder h σ (U u) D
    let X := before A V a + (u : ℂ) • leg₁ A a
    let Y := after A V a + (u : ℂ) • leg₁ A a
    adM (spinTotal A V V a) M = 0 ∧ M * X = Y * M := by
  have he := passage (u := u) (v := 0) (w := 0) (hg (u-0)) (hg (u-0)) a
  simp only [sub_zero, spinLinear, Complex.ofReal_zero, zero_smul, zero_add,
    add_comm ((u:ℂ) • _)] at he
  have hm := shifted hg hd a
  have hc := bond_constant A hi ht u
  exact cancel_source (M := product (U u) (U u)) he.1 he.2 (bond_total A V hi a)
    hc.1 hc.2 hm.1 hm.2

theorem trace_remainder (h : Two d) (σ : ℝ) (M D : PairM ι (Fin d)) :
    trace (remainder h σ M D) = 0 := by
  let W : TripleM ι (Fin d) (Fin d) := emb23 swapM
  have hw : W * W = 1 := by unfold W; rw [← emb23_mul, swapM_mul_swapM, emb23_one]
  have hp : trace (product D M) = trace (product M D) := by
    have ht : W * product D M = emb12 D * emb13 M * W := (swap_pair D M).symm
    rw [← one_mul (product D M), ← hw, mul_assoc, ht, trace_mul_comm W,
      mul_assoc, hw, mul_one, trace_mul_comm]
    rfl
  rw [remainder, trace_sub, trace_smul, trace_smul, trace_sub, hp, sub_self,
    ad_apply, trace_sub, trace_mul_comm, sub_self, smul_zero, smul_zero, sub_zero]

end Coincident

end Kpz.Yangian
