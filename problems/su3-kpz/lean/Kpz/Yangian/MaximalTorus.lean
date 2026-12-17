import Kpz.Yangian.Cartan
import Kpz.LaxFamily.Fresh

/-!
# A maximal commuting family from on-site matrices

Enlarge an orthonormal commuting family until the real coordinate space
admits no further orthogonal commuting direction. Complexifying its
centralizer then gives the zero root space.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.RootConstruction

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}


structure OrthoFamily (V : Rep G (Fin d)) (r : ℕ) where
  u : Fin r → Fin N → ℝ
  ortho : ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0
  comm : ∀ i j, adM (V.act (u i)) (V.act (u j)) = 0

namespace OrthoFamily

variable (C : OrthoFamily V r)

include C in
theorem card : r ≤ N := by
  have hi : LinearIndependent ℝ C.u := by
    refine Fintype.linearIndependent_iff.mpr fun z hz j => ?_
    have he := congrArg (fun x => x ⬝ᵥ C.u j) hz
    simpa [sum_dotProduct, smul_dotProduct, C.ortho] using he
  simpa using hi.fintype_card_le_finrank

def extend {v : Fin N → ℝ} (hv : v ⬝ᵥ v = 1) (ho : ∀ i, C.u i ⬝ᵥ v = 0)
    (hc : ∀ i, adM (V.act (C.u i)) (V.act v) = 0) : OrthoFamily V (r+1) where
  u := Fin.cons v C.u
  ortho := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp [hv]
    · simp [dotProduct_comm v, ho, Ne.symm (Fin.succ_ne_zero _)]
    · simp [ho]
    · simp [C.ortho]
  comm := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp [ad_apply]
    · simp [ad_skew (V.act v), hc]
    · simp [hc]
    · simp [C.comm]

theorem maximal (hm : ¬Nonempty (OrthoFamily V (r+1))) (x : Fin N → ℝ)
    (ho : ∀ i, C.u i ⬝ᵥ x = 0) (hc : ∀ i, adM (V.act (C.u i)) (V.act x) = 0) :
    x = 0 := by
  by_contra hx
  have hp : 0 < x ⬝ᵥ x :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
      (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
  let t := (Real.sqrt (x ⬝ᵥ x))⁻¹
  refine hm ⟨C.extend (v := t • x) ?_ ?_ ?_⟩
  · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    rw [show t*t = (x ⬝ᵥ x)⁻¹ by
      unfold t
      rw [← mul_inv, Real.mul_self_sqrt hp.le]]
    exact inv_mul_cancel₀ hp.ne'
  · intro i
    rw [dotProduct_smul, ho, smul_zero]
  · intro i
    rw [V.act_smul, map_smul, hc, smul_zero]

end OrthoFamily

structure Torus (V : Rep G (Fin d)) (r : ℕ) extends OrthoFamily V r where
  central : ∀ x : Fin N → ℝ, (∀ i, u i ⬝ᵥ x = 0) →
    (∀ i, adM (V.act (u i)) (V.act x) = 0) → x = 0

theorem torus (V : Rep G (Fin d)) : ∃ r, Nonempty (Torus V r) := by
  classical
  let p (r : ℕ) := Nonempty (OrthoFamily V r)
  have h0 : p 0 := ⟨⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
  let r := Nat.findGreatest p N
  obtain ⟨C⟩ := Nat.findGreatest_spec (Nat.zero_le N) h0 (P := p)
  have h : ¬ p (r+1) := by
    rintro ⟨B⟩
    exact Nat.findGreatest_is_greatest (P := p) (Nat.lt_succ_self r) B.card ⟨B⟩
  exact ⟨r, ⟨⟨C, C.maximal h⟩⟩⟩

namespace Torus

variable (C : Torus V r)

def H (i : Fin r) : One d := V.act (C.u i)

lemma herm (i : Fin r) : (C.H i)ᴴ = C.H i := V.act_herm _

lemma cartan (i : Fin r) : C.H i ∈ lieImage V := act_mem V _

lemma abelian (i j : Fin r) : adM (C.H i) (C.H j) = 0 := C.comm i j

lemma pairing (i : Fin r) (x : Fin N → ℝ) :
    ntr (C.H i * V.act x) = ((C.u i ⬝ᵥ x : ℝ) : ℂ) * (V.cT : ℂ) := by
  rw [H, V.act_eq_lc (C.u i), V.lc_apply, Finset.sum_mul, ntr_sum]
  simp only [smul_mul_assoc, ntr_smul, V.ntr_T_mul_act, dotProduct, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.sum_mul, mul_assoc]

lemma orth (i j : Fin r) :
    ntr (C.H i * C.H j) = if i = j then (V.cT : ℂ) else 0 := by
  rw [show C.H j = V.act (C.u j) from rfl, C.pairing, C.ortho]
  split <;> simp

lemma herm_zero (hV : V.cT ≠ 0) {X : One d} (hm : X ∈ lieImage V) (hh : Xᴴ = X)
    (hc : ∀ i, adM (C.H i) X = 0) (ho : ∀ i, ntr (C.H i * X) = 0) : X = 0 := by
  obtain ⟨v,rfl⟩ := hm
  rw [V.lc_eq_act_of_herm hV hh] at hc ho ⊢
  have h (i : Fin r) : C.u i ⬝ᵥ (fun b => (v b).re) = 0 := by
    have he := ho i
    rw [C.pairing] at he
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp he).resolve_right
      (Complex.ofReal_ne_zero.mpr hV))
  rw [C.central _ h hc, V.act_zero]

lemma zero (hV : V.cT ≠ 0) {X : One d} (hm : X ∈ lieImage V)
    (hc : ∀ i, adM (C.H i) X = 0) (ho : ∀ i, ntr (C.H i * X) = 0) : X = 0 := by
  have hm' : Xᴴ ∈ lieImage V := by
    obtain ⟨v,rfl⟩ := hm
    exact ⟨_, (V.lc_conjTranspose v).symm⟩
  have hc' (i : Fin r) : adM (C.H i) Xᴴ = 0 := by
    have he := congrArg Matrix.conjTranspose (hc i)
    rw [ad_apply,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,C.herm,
      conjTranspose_zero] at he
    exact sub_eq_zero.mpr (sub_eq_zero.mp he).symm
  have ho' (i : Fin r) : ntr (C.H i * Xᴴ) = 0 := by
    rw [ntr_mul_comm, ← C.herm i, ← conjTranspose_mul, ntr_conjTranspose, ho, star_zero]
  have hp := C.herm_zero hV ((lieImage V).add_mem hm hm')
    (by rw [conjTranspose_add,conjTranspose_conjTranspose,add_comm])
    (by intro i; rw [map_add,hc,hc',add_zero])
    (by intro i; rw [mul_add,ntr_add,ho,ho',add_zero])
  have hn := C.herm_zero hV ((lieImage V).smul_mem Complex.I ((lieImage V).sub_mem hm hm'))
    (by rw [conjTranspose_smul,conjTranspose_sub,conjTranspose_conjTranspose,
      Complex.star_def,Complex.conj_I,neg_smul,← smul_neg,neg_sub])
    (by intro i; rw [map_smul,map_sub,hc,hc',sub_zero,smul_zero])
    (by intro i; rw [mul_smul_comm,ntr_smul,mul_sub,ntr_sub,ho,ho',sub_zero,mul_zero])
  have he := sub_eq_zero.mp ((smul_eq_zero.mp hn).resolve_left Complex.I_ne_zero)
  rw [← he, ← two_smul ℂ] at hp
  exact (smul_eq_zero.mp hp).resolve_left two_ne_zero

end Torus
end Kpz.Yangian.RootConstruction

