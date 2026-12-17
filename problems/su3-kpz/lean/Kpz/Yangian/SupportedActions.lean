import Kpz.Yangian.SupportedPair

/-!
# Raising through one or two low-degree lowering operators

Roots of degree zero kill the highest vector in both directions.
A raising operator applied to a lowering of equal or smaller degree
can therefore return the highest vector only on the diagonal. The
corresponding formula with two lowerings gives the split coefficient.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.SimpleRoots

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalCurrent

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : RootBasis V I J} {D : SimpleRoots R K} {ρ ν : I → ℝ}
    {v : One d} {x : Matrix (Fin d) Unit ℂ}
    {f : K → ℕ} {a b c γ : J} {i j : K}

lemma zero_pairing (D : SimpleRoots R K) (ha : D.degree f a = 0) : D.pairing f a = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : 0 < f i
  · have hz := Nat.eq_zero_of_le_zero ((D.le_degree hi a).trans_eq ha)
    rw [hz,Nat.cast_zero,mul_zero]
  rw [Nat.eq_zero_of_le_zero (le_of_not_gt hi),Nat.cast_zero,zero_mul,zero_mul]

lemma one_pairing (D : SimpleRoots R K) (ha : D.degree f a = 1) (hi : 0 < f i)
    (hm : D.m i a = 1) : D.pairing f a = (f i:ℝ) * D.scale i := by
  classical
  obtain ⟨j,hj,_,he⟩ := D.degree_one ha
  have h : i = j := by
    by_contra hn
    rw [he i hi hn] at hm
    contradiction
  subst j
  rw [pairing,Finset.sum_eq_single i]
  · rw [hm,Nat.cast_one,mul_one]
  · intro k _ hk
    by_cases hp : 0 < f k
    · rw [he k hp hk,Nat.cast_zero,mul_zero]
    rw [Nat.eq_zero_of_le_zero (le_of_not_gt hp),Nat.cast_zero,zero_mul,zero_mul]
  exact fun h => (h (mem_univ _)).elim

namespace HighestWeight

variable (H : D.HighestWeight f v)

include H in
lemma raise_same (fr : RootFrame R ρ) (a : J) :
    R.E a * (R.F a * v) = (D.pairing f a:ℂ) • v := by
  have : Nonempty J := ⟨a⟩
  have he : R.E a * R.F a - R.F a * R.E a = _ := fr.coroot a
  rw [← mul_assoc,sub_eq_iff_eq_add.mp he,add_mul,mul_assoc,H.annihilated,mul_zero,
    add_zero,H.eigen.linear,← H.coefficients]
  exact congrArg (fun z : ℝ => (z:ℂ) • v) (dotProduct_comm (R.rootWeight a) H.ν)

include H in
lemma lower_zero (fr : RootFrame R ρ) (ha : D.degree f a = 0) :
    R.F a * v = 0 := by
  apply eq_zero_of_re_ntr_conjTranspose_mul_self
  rw [conjTranspose_mul,show (R.F a)ᴴ = R.E a from conjTranspose_conjTranspose _,
    mul_assoc,H.raise_same fr,D.zero_pairing ha,Complex.ofReal_zero,
    zero_smul,mul_zero,ntr_eq_zero_of_trace _ (trace_zero _ _),Complex.zero_re]

include H in
lemma raise_other (fr : RootFrame R ρ) (h : a ≠ b) (hle : D.degree f b ≤ D.degree f a) :
    R.E a * (R.F b * v) = 0 := by
  rw [H.highest.offDiagonal h,neg_eq_zero]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases he : R.N a k b = 0
  · rw [he,Complex.ofReal_zero,zero_smul]
  have hz : D.degree f k = 0 := by
    have := D.degree_add f he
    omega
  rw [H.lower_zero fr hz,smul_zero]

include H in
lemma raise_above (fr : RootFrame R ρ) (h : D.degree f b < D.degree f a) :
    R.E a * (R.F b * v) = 0 := H.raise_other fr (ne_of_apply_ne _ h.ne.symm) h.le

lemma high_mixed (D : SimpleRoots R K) (f : K → ℕ) (h : D.degree f a < D.degree f c) :
    adM (R.F a) (R.E c) = ∑ u, (R.N a u c:ℂ) • R.E u := by
  rw [RootBrackets.F,R.mixed a c (ne_of_apply_ne _ h.ne)]
  refine Finset.sum_congr rfl fun u _ => ?_
  have he : R.N c u a = 0 := by
    by_contra hn
    have := D.degree_add f hn
    omega
  rw [he,Complex.ofReal_zero,zero_smul,add_zero]

include H in
lemma raise_two (fr : RootFrame R ρ) (ha : D.degree f a = 1)
    (hb : D.degree f b = 1) (hc : 2 ≤ D.degree f c) :
    R.E c * (R.F a * (R.F b * v)) =
      -((R.N a b c:ℂ) * (D.pairing f b:ℂ)) • v := by
  classical
  have he : R.E c * R.F a =
      R.F a * R.E c - ∑ u, (R.N a u c:ℂ) • R.E u := by
    rw [← high_mixed D f (a:=a) (c:=c) (by omega),ad_apply,sub_sub_cancel]
  rw [← mul_assoc,he,sub_mul,mul_assoc,H.raise_above fr (b:=b) (a:=c) (by omega),
    mul_zero,zero_sub,Finset.sum_mul,Finset.sum_eq_single b]
  · rw [smul_mul_assoc,H.raise_same fr,smul_smul,neg_smul]
  · intro k _ hk
    by_cases hz : R.N a k c = 0
    · rw [hz,Complex.ofReal_zero,zero_smul,zero_mul]
    have h := D.degree_add f hz
    rw [smul_mul_assoc,H.raise_other fr hk (by omega),smul_zero]
  exact fun h => (h (mem_univ _)).elim

end HighestWeight

end Kpz.Yangian.SimpleRoots

