import Kpz.Yangian.MixedRow
import Kpz.ThermalRegister.CanonicalAdjoint

/-!
# Rows whose size is measured by one integer

A row is a monic quadratic polynomial in the rapidity whose linear
term couples the generators of the register to those of the site. Here
its coefficients are bounded in terms of one integer, the size of the
register. When the rapidity is at least this size, the normalized row
is close to the identity and the error is quadratic in the ratio of
the two.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Kpz.Lax
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α] {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {C : ℝ}

/-- The commutation relations of the Lie algebra. -/
def Brackets (G : LieAlg N) (T : Fin N → Mat α) : Prop :=
  ∀ a b, adM (T a) (T b) = Complex.I • ∑ e, (G.f a b e : ℂ) • T e

namespace Brackets

variable {T : Fin N → Mat α} (h : Brackets G T)
include h

open Kpz.ThermalRegister.Casimir (adjointT adjointT_apply adjointT_irred)

/-- Generators of any representation, reducible or not, are orthogonal and have equal norms. -/
theorem trace_form : ∃ z : ℂ, ∀ a b, ntr (T a * T b) = if a = b then z else 0 := by
  let Z : One N := Matrix.of fun a b => ntr (T a * T b)
  have hz (a : Fin N) : Z * adjointT G a = adjointT G a * Z := by
    ext i j
    have he := ntr_ad (T a) (T i) (T j)
    rw [h,h] at he
    simp only [ntr_sum,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,ntr_smul,
      Finset.mul_sum] at he
    have he' := congrArg Neg.neg he
    rw [neg_neg] at he'
    simp only [Z,Matrix.mul_apply,of_apply,adjointT_apply,G.f_anti23 a _ i,
      Complex.ofReal_neg,mul_neg,neg_mul,Finset.sum_neg_distrib]
    refine Eq.trans ?_ (he'.symm.trans ?_)
    · exact sum_congr rfl fun k _ => by ring
    · congr 1
      exact sum_congr rfl fun k _ => by ring
  obtain ⟨z,hz⟩ := adjointT_irred G Z hz
  refine ⟨z,fun a b => ?_⟩
  have e := congrFun (congrFun hz a) b
  simpa only [Z,of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    mul_ite, mul_one,mul_zero] using e

theorem trace_zero (a : Fin N) : ntr (T a) = 0 := by
  have hz (X Y : Mat α) : ntr (adM X Y) = 0 := by
    rw [ad_apply,ntr_sub,ntr_mul_comm,sub_self]
  have hs : ∑ b, adM (T b) (adM (T b) (T a)) = (G.Cadj:ℂ) • T a := by
    simp only [h _ _,map_smul,map_sum,Finset.smul_sum,smul_smul]
    have he (b c e : Fin N) :
        Complex.I * (G.f b a c:ℂ) * (Complex.I * G.f b c e) = ↑(G.f b a c * G.f b e c) := by
      rw [G.f_anti23 b c e,Complex.ofReal_mul,Complex.ofReal_neg]
      linear_combination (-(G.f b a c:ℂ) * G.f b e c) * Complex.I_mul_I
    simp_rw [he]
    conv_lhs =>
      enter [2,b]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul,← Complex.ofReal_sum,G.casimir,apply_ite Complex.ofReal,
      Complex.ofReal_zero,ite_smul,zero_smul,sum_ite_eq,mem_univ,ite_true]
  have ht := congrArg ntr hs
  simp only [ntr_sum,hz,sum_const_zero,ntr_smul] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left (Complex.ofReal_ne_zero.mpr G.Cadj_pos.ne')

theorem real_form (hT : ∀ a, (T a)ᴴ = T a) :
    ∃ v : ℝ, 0 ≤ v ∧ ∀ a b, ntr (T a * T b) = if a = b then (v:ℂ) else 0 := by
  obtain ⟨z,hz⟩ := h.trace_form
  by_cases ha : Nonempty (Fin N)
  · obtain ⟨a⟩ := ha
    have e := (hz a a).trans (ite_eq_left rfl)
    have h₀ := re_ntr_conjTranspose_mul_self_nonneg (T a)
    rw [hT,e] at h₀
    have hr : star z = z := by
      rw [← e,← ntr_conjTranspose,conjTranspose_mul,hT]
    exact ⟨z.re,h₀,by rw [Complex.conj_eq_iff_re.mp hr]; exact hz⟩
  · exact ⟨0,le_refl _,fun a => (ha ⟨a⟩).elim⟩

end Brackets

/-- A row with a register of size `s`. The bounds on its coefficients
involve a constant that does not depend on the size. -/
structure ScaledRow (V : Rep G (Fin d)) (α : Type) [Fintype α] [DecidableEq α] (s : ℕ) (C : ℝ)
    extends Mixed.Row V α where
  bracket : Brackets G T
  pos : 0 < C
  r : ℝ → ℝ
  r_pos : ∀ u, 0 < r u
  norm : ∀ u, (L u)ᴴ * L u = ((r u:ℂ)^2) • 1
  r_lower : ∀ u, u^2 ≤ r u
  r_upper : 1 ≤ s → ∀ u, r u ≤ u^2+C*(s:ℝ)^2
  skew : star c = -c
  scalar_le : 1 ≤ s → ‖c‖ ≤ C*s
  letter_le : 1 ≤ s → ∀ a, ‖T a‖ ≤ C*s
  linear_le : 1 ≤ s → ‖Mixed.leading V T c‖ ≤ C*s
  constant_le : 1 ≤ s → ‖L 0‖ ≤ C*(s:ℝ)^2

namespace ScaledRow

variable (P : ScaledRow V α s C)

lemma normalized (u : ℝ) : ((P.r u:ℂ)⁻¹ • P.L u)ᴴ * ((P.r u:ℂ)⁻¹ • P.L u) = 1 := by
  have hr : (P.r u:ℂ) ≠ 0 := by exact_mod_cast (P.r_pos u).ne'
  rw [conjTranspose_smul,star_inv₀,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,P.norm,smul_smul,smul_smul,
    ← sq,inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 hr),one_smul]

/-- The unitary gate at a real rapidity. -/
def gate (u : ℝ) : Gate α d :=
  ⟨(P.r u:ℂ)⁻¹ • P.L u,P.normalized u,mul_eq_one_comm.mp (P.normalized u)⟩

lemma normalized_L (u : ℝ) : P.L u = (P.r u:ℂ) • (P.gate u).R :=
  (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (P.r_pos u).ne') _).symm

theorem rotate (u : ℝ) (a : Fin N) :
    Commute (P.gate u).R (auxHom α _ (P.T a) + siteHom α _ (V.T a)) :=
  (P.symmetry u a).smul_left _

/-- The linear coefficient. -/
def lin : PairM α (Fin d) := Mixed.leading V P.T P.c

lemma expand (u : ℝ) : P.L u = P.L 0 + (u:ℂ) • P.lin + (u:ℂ)^2 • 1 := P.expansion u

def variance : ℝ := (P.bracket.real_form P.herm).choose

lemma variance_nonneg : 0 ≤ P.variance := (P.bracket.real_form P.herm).choose_spec.1

lemma trace_orth (a b : Fin N) :
    ntr (P.T a * P.T b) = if a = b then (P.variance:ℂ) else 0 :=
  (P.bracket.real_form P.herm).choose_spec.2 a b

/-- A generator divided by the size. -/
def letter (a : Fin N) : Mat α := (s:ℂ)⁻¹ • P.T a

omit [Fintype α] [DecidableEq α] in
private lemma scale_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : E} {k : ℕ} (hs : 1 ≤ s)
    (h : ‖X‖ ≤ C*(s:ℝ)^k) : ‖((s:ℂ)^k)⁻¹ • X‖ ≤ C := by
  have hs' : 0 < (s:ℝ)^k := pow_pos (by exact_mod_cast hs) k
  rw [norm_smul,norm_inv,norm_pow,Complex.norm_natCast,inv_mul_le_iff₀ hs',mul_comm]
  exact h

lemma norm_letter (hs : 1 ≤ s) (a : Fin N) : ‖P.letter a‖ ≤ C := by
  simpa only [pow_one] using! scale_le (k:=1) hs (by simpa only [pow_one] using P.letter_le hs a)

lemma norm_linear (hs : 1 ≤ s) : ‖(s:ℂ)⁻¹ • P.lin‖ ≤ C := by
  simpa only [pow_one] using scale_le (k:=1) hs (by simpa only [pow_one] using! P.linear_le hs)

lemma norm_scalar (hs : 1 ≤ s) : ‖(s:ℂ)⁻¹ * P.c‖ ≤ C := by
  simpa only [pow_one] using! scale_le (k:=1) hs (by simpa only [pow_one] using P.scalar_le hs)

lemma norm_constant (hs : 1 ≤ s) : ‖((s:ℂ)^2)⁻¹ • P.L 0‖ ≤ C := scale_le hs (P.constant_le hs)

lemma lin_total (a : Fin N) : Commute P.lin (Mixed.pair (P.T a) (V.T a)) := by
  have h₁ := (P.symmetry 1 a).sub_left (P.symmetry 0 a)
  have he : P.L 1 - P.L 0 = P.lin + 1 := by
    rw [P.expand 1,Complex.ofReal_one,one_pow,one_smul,one_smul]
    abel
  rw [he] at h₁
  simpa using h₁.sub_left (Commute.one_left _)

variable [Nonempty α] [NeZero d]

/-- The gate at a rapidity no smaller than the size of the register. -/
theorem expansion_bound (hs : 1 ≤ s) {u : ℝ} (hu : (s:ℝ) ≤ u) :
    ‖(P.gate u).R - 1 - (((s:ℝ)/u:ℝ):ℂ) • (s:ℂ)⁻¹ • P.lin‖ ≤ C*(2+C)*((s:ℝ)/u)^2 := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hu' := hs'.trans_le hu
  have hr := P.r_pos u
  have hC := P.pos
  have hz : (s:ℂ) ≠ 0 := by exact_mod_cast hs'.ne'
  have hw : (u:ℂ) ≠ 0 := by exact_mod_cast hu'.ne'
  have hv : (P.r u:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have ht : (s:ℝ)/u ≤ 1 := (div_le_one hu').mpr hu
  have he : (P.gate u).R - 1 - (((s:ℝ)/u:ℝ):ℂ) • (s:ℂ)⁻¹ • P.lin =
      ((u^2/P.r u-1:ℝ):ℂ) • ((1:PairM α (Fin d)) + (((s:ℝ)/u:ℝ):ℂ) • (s:ℂ)⁻¹ • P.lin) +
        (((s:ℝ)^2/P.r u:ℝ):ℂ) • ((s:ℂ)^2)⁻¹ • P.L 0 := by
    change (P.r u:ℂ)⁻¹ • P.L u - 1 - _ = _
    rw [P.expand u]
    have h₁ : ((u:ℂ)^2/P.r u)*((s:ℂ)/(u:ℂ))*(s:ℂ)⁻¹ = (P.r u:ℂ)⁻¹*u := by field_simp
    have h₂ : ((s:ℂ)^2/P.r u)*((s:ℂ)^2)⁻¹ = (P.r u:ℂ)⁻¹ := by field_simp
    push_cast
    linear_combination (norm := module) -h₁ • P.lin - h₂ • P.L 0
  have hq : (s:ℝ)^2/P.r u ≤ ((s:ℝ)/u)^2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (P.r_lower u)
  have h₁ : ‖((u^2/P.r u-1:ℝ):ℂ)‖ ≤ C*((s:ℝ)/u)^2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr ((div_le_one hr).mpr (P.r_lower u)))]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hq hC.le)
    rw [neg_sub,← mul_div_assoc,sub_le_iff_le_add,← add_div,le_div_iff₀ hr,one_mul]
    linarith [P.r_upper hs u]
  have h₂ : ‖(((s:ℝ)/u:ℝ):ℂ) • (s:ℂ)⁻¹ • P.lin‖ ≤ C := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans (P.norm_linear hs)
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul _ (((s:ℂ)^2)⁻¹ • P.L 0),Complex.norm_real ((s:ℝ)^2/P.r u),Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (s:ℝ)^2/P.r u)]
  calc
    _ ≤ C*((s:ℝ)/u)^2*(1+C)+((s:ℝ)/u)^2*C := by
      gcongr
      · exact (norm_add_le _ _).trans (add_le_add norm_one.le h₂)
      · exact P.norm_constant hs
    _ = _ := by ring

end ScaledRow

/-- Registers of every size, with the unitary that interchanges any two of
them. The rapidities are proportional to the sizes, with slope `u`. -/
structure RowFamily (V : Rep G (Fin d)) (C : ℝ) where
  Carrier : ℕ → Type
  finite : ∀ s, Fintype (Carrier s)
  decidable : ∀ s, DecidableEq (Carrier s)
  inhabited : ∀ s, Nonempty (Carrier s)
  register : ∀ s, ScaledRow V (Carrier s) s C
  positive : 0 < V.cT
  variance : ∀ s : ℕ, (s:ℝ)^2 ≤ 2*N*(register s).variance
  link : ℝ → ∀ s t, PairM (Carrier s) (Carrier t)
  link_left : ∀ (u : ℝ) (s t : ℕ), (link u s t)ᴴ * link u s t = 1
  link_right : ∀ (u : ℝ) (s t : ℕ), link u s t * (link u s t)ᴴ = 1
  link_total : ∀ (u : ℝ) (s t : ℕ) (a : Fin N), Commute (link u s t)
    (auxHom _ _ ((register s).T a) + siteHom _ _ ((register t).T a))
  link_cross : ∀ (u : ℝ) (s t : ℕ) (z : ℝ),
    emb12 (link u s t) * emb13 ((register s).L (u*s+z)) * emb23 ((register t).L (u*t+z)) =
      emb23 ((register t).L (u*t+z)) * emb13 ((register s).L (u*s+z)) * emb12 (link u s t)

namespace RowFamily

variable (T : RowFamily V C)

instance (s : ℕ) : Fintype (T.Carrier s) := T.finite s
instance (s : ℕ) : DecidableEq (T.Carrier s) := T.decidable s
instance (s : ℕ) : Nonempty (T.Carrier s) := T.inhabited s

lemma cost_pos (T : RowFamily V C) : 0 < C := (T.register 0).pos

end RowFamily

end Kpz.ThermalCurrent
