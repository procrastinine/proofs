import Kpz.Rows.Stack
import Kpz.LaxFamily.Fresh
import Kpz.LaxChain.KappaBound

/-!
# Fresh registers for an arbitrary gate (lem:fresh, weak form)

For a unitary `U` on `Aux ⊗ ℂ^d`, `FreshC U a` says that the fresh-register map
`Φ_U(Y) = τ_site(U^*(1 ⊗ Y)U)` has squared norm at most `a` on the traceless `Y` (normalized
Hilbert–Schmidt norms), the hypothesis (R7) of def:lax-family.

* `FreshC.spec`: the same bound for `Φ_U ⊗ id` on operators with spectators whose partial trace
  over the site vanishes (lem:lf-fresh with spectators);
* `fresh_core`, `FreshC.stack`, `FreshC.stack'`: **lem:fresh in the weak form of the proof of
  thm:lax-family**: if the gates of two registers have constants `a ≤ 1` and `b`, the stacked
  gate has constant `1 - (1-a)(1-b)` (the created part is orthogonal to the part passed on,
  Pythagoras);
* `Gate.pow_fresh`: the gate `G.pow n` of `n` registers has constant `α_n = 1 - (1-p)^n` for
  `U = R` and `U = R^*`;
* `lax_freshC`: the zero-rapidity gate of a Lax family has constant `p_s = κ²γ_s/W_s²`
  (`Kpz.LaxFamily.lfFresh`), for `R` and `R^* = -R`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset
open scoped Kronecker

namespace Kpz.Rows

open Kpz.LaxFamily Kpz.LaxChain

section FreshDef

variable {β σ : Type} [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ] {d : ℕ}

/-- The fresh-register map `Y ↦ τ_site(U^*(1 ⊗ Y)U)` has squared norm at most `a` on the
traceless `Y` (normalized Hilbert–Schmidt norms). -/
def FreshC (U : Matrix (β × Fin d) (β × Fin d) ℂ) (a : ℝ) : Prop :=
  ∀ Y : Matrix (Fin d) (Fin d) ℂ, trace Y = 0 →
    (ntr ((trR (Uᴴ * ((1 : Matrix β β ℂ) ⊗ₖ Y) * U))ᴴ
      * trR (Uᴴ * ((1 : Matrix β β ℂ) ⊗ₖ Y) * U))).re ≤ a * (ntr (Yᴴ * Y)).re

/-- **The fresh-register map with spectators**: `Φ_U ⊗ id` has squared norm at most `a` on the
operators on `ℂ^d ⊗ 𝒮` with vanishing partial trace over the site. -/
theorem FreshC.spec {U : Matrix (β × Fin d) (β × Fin d) ℂ} {a : ℝ} (hU : FreshC U a)
    (Y : Matrix (Fin d × σ) (Fin d × σ) ℂ) (hY : ∀ τ τ', ∑ x, Y (x, τ) (x, τ') = 0) :
    (ntr ((trMid ((emb12 (κ' := σ) U)ᴴ * emb23 (ι := β) Y * emb12 U))ᴴ
        * trMid ((emb12 (κ' := σ) U)ᴴ * emb23 (ι := β) Y * emb12 U))).re
      ≤ a * (ntr (Yᴴ * Y)).re := by
  have hσ : (0 : ℝ) ≤ (Fintype.card σ : ℝ)⁻¹ := by positivity
  rw [re_ntr_sq_blocks Y, re_ntr_sq_blocks]
  simp only [specBlock_trMid]
  calc _ ≤ (Fintype.card σ : ℝ)⁻¹ * ∑ τ, ∑ τ',
          a * (ntr ((specBlock Y τ τ')ᴴ * specBlock Y τ τ')).re :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun τ' _ =>
          hU _ (by rw [Matrix.trace]; exact hY τ τ')) hσ
    _ = _ := by simp only [← Finset.mul_sum]; ring

lemma FreshC.mono {U : Matrix (β × Fin d) (β × Fin d) ℂ} {a b : ℝ} (hU : FreshC U a)
    (hab : a ≤ b) : FreshC U b := fun Y hY =>
  (hU Y hY).trans (mul_le_mul_of_nonneg_right hab (re_ntr_conjTranspose_mul_self_nonneg Y))

lemma FreshC.neg {U : Matrix (β × Fin d) (β × Fin d) ℂ} {a : ℝ} (hU : FreshC U a) :
    FreshC (-U) a := by
  intro Y hY
  have e : (-U)ᴴ * ((1 : Matrix β β ℂ) ⊗ₖ Y) * -U = Uᴴ * ((1 : Matrix β β ℂ) ⊗ₖ Y) * U := by
    rw [conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  rw [e]; exact hU Y hY

lemma ntr_one_kron [Nonempty β] {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ) :
    ntr ((1 : Matrix β β ℂ) ⊗ₖ A) = ntr A := by
  unfold ntr
  rw [trace_kronecker, trace_one, Fintype.card_prod]
  have : (Fintype.card β : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  push_cast
  field_simp

/-- Every unitary has constant `1`: `Φ_U` is a contraction. -/
lemma freshC_one [NeZero d] [Nonempty β] {U : Matrix (β × Fin d) (β × Fin d) ℂ}
    (hU : U * Uᴴ = 1) : FreshC U 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  intro Y _
  refine (re_ntr_trR_le _).trans (le_of_eq ?_)
  have e1 : (Uᴴ * ((1 : Matrix β β ℂ) ⊗ₖ Y) * U)ᴴ * (Uᴴ * ((1 : Matrix β β ℂ) ⊗ₖ Y) * U)
      = Uᴴ * ((1 : Matrix β β ℂ) ⊗ₖ (Yᴴ * Y)) * U := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker,
      conjTranspose_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hU, Matrix.one_mul, ← Matrix.mul_assoc (1 ⊗ₖ Yᴴ),
      ← mul_kronecker_mul, Matrix.mul_one]
  rw [e1, ntr_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, ntr_one_kron, one_mul]

end FreshDef

/-! ### The stacking lemma in the triple tensor product -/

section Core

variable {ι κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ'] [DecidableEq κ'] {d : ℕ}

lemma emb23_conjTranspose' (h : Matrix (Fin d × κ') (Fin d × κ') ℂ) :
    (emb23 (ι := ι) h)ᴴ = emb23 hᴴ := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩
  simp only [conjTranspose_apply, emb23_apply, star_mul']
  by_cases h1 : a = a'
  · subst h1; simp
  · simp [h1, Ne.symm h1]

lemma emb23_add' (h h' : Matrix (Fin d × κ') (Fin d × κ') ℂ) :
    emb23 (ι := ι) (h + h') = emb23 h + emb23 h' := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩
  simp only [emb23_apply, Matrix.add_apply, mul_add]

lemma emb23_one_kron (M : Matrix κ' κ' ℂ) :
    emb23 (ι := ι) ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ M) = emb13 ((1 : Matrix ι ι ℂ) ⊗ₖ M) := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩
  simp only [emb23_apply, emb13_apply, kronecker_apply, Matrix.one_apply]
  split_ifs <;> simp

lemma emb13_one_kron_comm_emb12 (M : Matrix κ' κ' ℂ) (A : Matrix (ι × Fin d) (ι × Fin d) ℂ) :
    Commute (emb13 (κ := Fin d) ((1 : Matrix ι ι ℂ) ⊗ₖ M)) (emb12 (κ' := κ') A) := by
  show _ * _ = _ * _
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, emb13_apply, emb12_apply, kronecker_apply,
    Matrix.one_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  ring

lemma ntr_trMid (X : Matrix (ι × Fin d × κ') (ι × Fin d × κ') ℂ) : ntr (trMid X) = ntr X := by
  unfold ntr trace
  simp only [diag_apply, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  simp only [show ∀ a y, trMid X (a, y) (a, y)
    = (Fintype.card (Fin d) : ℂ)⁻¹ * ∑ x, X (a, x, y) (a, x, y) from fun _ _ => rfl]
  simp only [← Finset.mul_sum, mul_inv]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
  ring

lemma ntr_emb23 [Nonempty ι] (h : Matrix (Fin d × κ') (Fin d × κ') ℂ) :
    ntr (emb23 (ι := ι) h) = ntr h := by
  have e : emb23 (ι := ι) h = (1 : Matrix ι ι ℂ) ⊗ₖ h := by
    ext ⟨a, x, y⟩ ⟨a', x', y'⟩
    simp [emb23_apply, kronecker_apply, Matrix.one_apply]
  rw [e, ntr_one_kron]

lemma ntr_trL {κ : Type*} [Fintype κ] [DecidableEq κ] (X : Matrix (κ × κ') (κ × κ') ℂ) :
    ntr (trL X) = ntr X := by
  unfold ntr trace
  simp only [diag_apply, trL_apply, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  rw [← Finset.mul_sum, Finset.sum_comm, mul_inv]
  ring

/-- `Re τ((1 ⊗ M)^* X) = Re τ(M^* τ_1 X)`. -/
lemma ntr_one_kron_mul {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ' κ' ℂ)
    (X : Matrix (κ × κ') (κ × κ') ℂ) :
    ntr (((1 : Matrix κ κ ℂ) ⊗ₖ M)ᴴ * X) = ntr (Mᴴ * trL X) := by
  rw [← ntr_trL, conjTranspose_kronecker, conjTranspose_one, trL_one_kron_mul]

lemma re_ntr_add_sq {κ : Type*} [Fintype κ] [DecidableEq κ] (P T : Matrix κ κ ℂ)
    (h : (ntr (Pᴴ * T)).re = 0) :
    (ntr ((P + T)ᴴ * (P + T))).re = (ntr (Pᴴ * P)).re + (ntr (Tᴴ * T)).re := by
  have h2 : (ntr (Tᴴ * P)).re = 0 := by
    rw [show Tᴴ * P = (Pᴴ * T)ᴴ by rw [conjTranspose_mul, conjTranspose_conjTranspose],
      ntr_conjTranspose, Complex.star_def, Complex.conj_re, h]
  rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ntr_add, ntr_add, ntr_add,
    Complex.add_re, Complex.add_re, Complex.add_re, h, h2]
  ring

variable [Nonempty ι] [Nonempty κ'] [NeZero d]

/-- **lem:fresh, weak form, one stacking step** (proof of thm:lax-family), on
`ι ⊗ ℂ^d ⊗ κ'`: the gate `U = (1 ⊗ B)(A ⊗ 1)`, `A` on `ι ⊗ ℂ^d` with constant `a ≤ 1`,
`B` on `ℂ^d ⊗ κ'` whose fresh map (traced over the site) has constant `b`. Then `U` has constant
`1 - (1-a)(1-b)`. -/
theorem fresh_core (A : Matrix (ι × Fin d) (ι × Fin d) ℂ) (hA : A * Aᴴ = 1)
    (B : Matrix (Fin d × κ') (Fin d × κ') ℂ) (hB : B * Bᴴ = 1) {a b : ℝ} (ha : FreshC A a)
    (ha1 : a ≤ 1)
    (hb : ∀ Z : Matrix (Fin d) (Fin d) ℂ, trace Z = 0 →
      (ntr ((trL (Bᴴ * (Z ⊗ₖ (1 : Matrix κ' κ' ℂ)) * B))ᴴ
        * trL (Bᴴ * (Z ⊗ₖ (1 : Matrix κ' κ' ℂ)) * B))).re ≤ b * (ntr (Zᴴ * Z)).re)
    (Z : Matrix (Fin d) (Fin d) ℂ) (hZ : trace Z = 0) :
    (ntr ((trMid ((emb23 B * emb12 A)ᴴ * emb23 (ι := ι) (Z ⊗ₖ (1 : Matrix κ' κ' ℂ))
          * (emb23 B * emb12 A)))ᴴ
        * trMid ((emb23 B * emb12 A)ᴴ * emb23 (ι := ι) (Z ⊗ₖ (1 : Matrix κ' κ' ℂ))
          * (emb23 B * emb12 A)))).re
      ≤ (1 - (1 - a) * (1 - b)) * (ntr (Zᴴ * Z)).re := by
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  have hA' : Aᴴ * A = 1 := mul_eq_one_comm.mp hA
  have hB' : Bᴴ * B = 1 := mul_eq_one_comm.mp hB
  set Q := Bᴴ * (Z ⊗ₖ (1 : Matrix κ' κ' ℂ)) * B with hQ
  set M := trL Q with hM
  set Q0 := Q - (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ M with hQ0
  have htrQ0 : trL Q0 = 0 := by
    rw [hQ0, trL_sub, trL_kron, ntr_one, one_smul, ← hM, sub_self]
  -- the conjugated operator
  have e1 : (emb23 B * emb12 A)ᴴ * emb23 (ι := ι) (Z ⊗ₖ (1 : Matrix κ' κ' ℂ))
        * (emb23 B * emb12 A)
      = (emb12 (κ' := κ') A)ᴴ * emb23 (ι := ι) Q * emb12 A := by
    rw [conjTranspose_mul, emb23_conjTranspose', hQ, emb23_mul, emb23_mul]
    simp only [Matrix.mul_assoc]
  have e2 : (emb12 (κ' := κ') A)ᴴ * emb23 (ι := ι) ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ M)
      * emb12 A = emb23 (ι := ι) ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ M) := by
    rw [emb23_one_kron, Matrix.mul_assoc, (emb13_one_kron_comm_emb12 M A).eq,
      ← Matrix.mul_assoc, emb12_conjTranspose, ← emb12_mul, hA', emb12_one, Matrix.one_mul]
  set T0 := trMid ((emb12 (κ' := κ') A)ᴴ * emb23 (ι := ι) Q0 * emb12 A) with hT0
  have hQsplit : Q = (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ M + Q0 := by rw [hQ0]; abel
  have hPhi : trMid ((emb23 B * emb12 A)ᴴ * emb23 (ι := ι) (Z ⊗ₖ (1 : Matrix κ' κ' ℂ))
        * (emb23 B * emb12 A)) = (1 : Matrix ι ι ℂ) ⊗ₖ M + T0 := by
    rw [e1]
    conv_lhs => rw [hQsplit]
    rw [emb23_add', Matrix.mul_add, Matrix.add_mul, e2, trMid_add, trMid_emb23, trL_kron, ntr_one,
      one_smul]
  -- the created part
  have hT0b : (ntr (T0ᴴ * T0)).re ≤ a * (ntr (Q0ᴴ * Q0)).re := by
    refine ha.spec Q0 fun τ τ' => ?_
    have h := congrArg (fun X => X τ τ') htrQ0
    simp only [trL_apply, Matrix.zero_apply] at h
    have hd : (Fintype.card (Fin d) : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero)
    exact (mul_eq_zero.mp h).resolve_left hd
  -- orthogonality of the two parts
  have hcross1 : (ntr (((1 : Matrix ι ι ℂ) ⊗ₖ M)ᴴ * T0)).re = 0 := by
    set C := emb13 (κ := Fin d) ((1 : Matrix ι ι ℂ) ⊗ₖ Mᴴ) with hC
    have hCc : Commute C (emb12 (κ' := κ') A)ᴴ := by
      rw [emb12_conjTranspose]; exact emb13_one_kron_comm_emb12 Mᴴ Aᴴ
    have e3 : ((1 : Matrix ι ι ℂ) ⊗ₖ M)ᴴ * T0
        = trMid (C * ((emb12 (κ' := κ') A)ᴴ * emb23 (ι := ι) Q0 * emb12 A) * emb13 1) := by
      rw [trMid_emb13_mul_mul, Matrix.mul_one, conjTranspose_kronecker, conjTranspose_one]
    have e4 : ntr (C * ((emb12 (κ' := κ') A)ᴴ * emb23 (ι := ι) Q0 * emb12 A) * emb13 1)
        = ntr (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ M)ᴴ * Q0) := by
      calc ntr (C * ((emb12 (κ' := κ') A)ᴴ * emb23 (ι := ι) Q0 * emb12 A) * emb13 1)
          = ntr ((emb12 (κ' := κ') A)ᴴ * (C * emb23 (ι := ι) Q0 * emb12 A)) := by
            rw [emb13_one, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hCc.eq]
            simp only [Matrix.mul_assoc]
        _ = ntr (C * emb23 (ι := ι) Q0 * (emb12 A * (emb12 (κ' := κ') A)ᴴ)) := by
            rw [ntr_mul_comm]; simp only [Matrix.mul_assoc]
        _ = ntr (emb23 (ι := ι) (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Mᴴ) * Q0)) := by
            rw [emb12_conjTranspose, ← emb12_mul, hA, emb12_one, Matrix.mul_one, emb23_mul,
              emb23_one_kron]
        _ = _ := by rw [ntr_emb23, conjTranspose_kronecker, conjTranspose_one]
    rw [e3, ntr_trMid, e4, ntr_one_kron_mul, htrQ0, Matrix.mul_zero]
    simp [ntr]
  have hcross2 : (ntr (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ M)ᴴ * Q0)).re = 0 := by
    rw [ntr_one_kron_mul, htrQ0, Matrix.mul_zero]
    simp [ntr]
  -- norms
  have hnP : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ],
      ntr (((1 : Matrix κ κ ℂ) ⊗ₖ M)ᴴ * ((1 : Matrix κ κ ℂ) ⊗ₖ M)) = ntr (Mᴴ * M) := by
    intro κ _ _ _
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
      ntr_one_kron]
  have hnQ : ntr (Qᴴ * Q) = ntr (Zᴴ * Z) := by
    have e5 : Qᴴ * Q = Bᴴ * ((Zᴴ * Z) ⊗ₖ (1 : Matrix κ' κ' ℂ)) * B := by
      rw [hQ, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        conjTranspose_kronecker, conjTranspose_one]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc B Bᴴ, hB, Matrix.one_mul, ← Matrix.mul_assoc (Zᴴ ⊗ₖ _),
        ← mul_kronecker_mul, Matrix.mul_one]
    rw [e5, ntr_mul_comm, ← Matrix.mul_assoc, hB, Matrix.one_mul, ntr_kron_one]
  have hPy1 := re_ntr_add_sq _ _ hcross1
  have hPy2 := re_ntr_add_sq _ _ hcross2
  rw [hnP] at hPy1 hPy2
  rw [← hQsplit, hnQ] at hPy2
  rw [hPhi, hPy1]
  have hbZ := hb Z hZ
  have hz := re_ntr_conjTranspose_mul_self_nonneg Z
  have hq0 := re_ntr_conjTranspose_mul_self_nonneg Q0
  have h1a : 0 ≤ 1 - a := by linarith
  have := mul_le_mul_of_nonneg_left hbZ h1a
  nlinarith

end Core

/-! ### Reindexing the registers -/

section Reindex

variable {β β' : Type} [Fintype β] [DecidableEq β] [Fintype β'] [DecidableEq β'] {d : ℕ}

lemma ntr_submatrix_equiv {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq μ] [DecidableEq ν]
    (e : μ ≃ ν) (M : Matrix ν ν ℂ) : ntr (M.submatrix e e) = ntr M := by
  unfold ntr
  rw [Kpz.Rows.Finite.trace_submatrix_equiv, Fintype.card_congr e]

lemma trR_submatrix (σ : β' ≃ β) (M : Matrix (β × Fin d) (β × Fin d) ℂ) :
    trR (M.submatrix (Equiv.prodCongr σ (Equiv.refl _)) (Equiv.prodCongr σ (Equiv.refl _)))
      = (trR M).submatrix σ σ := by
  ext b b'
  simp [trR_apply]

/-- The constant of the fresh map does not depend on how the register is labelled. -/
lemma FreshC.submatrix {U : Matrix (β × Fin d) (β × Fin d) ℂ} {a : ℝ} (hU : FreshC U a)
    (σ : β' ≃ β) :
    FreshC (U.submatrix (Equiv.prodCongr σ (Equiv.refl _)) (Equiv.prodCongr σ (Equiv.refl _)))
      a := by
  intro Y hY
  set f : β' × Fin d ≃ β × Fin d := Equiv.prodCongr σ (Equiv.refl _)
  have h1 : (1 : Matrix β' β' ℂ) ⊗ₖ Y = ((1 : Matrix β β ℂ) ⊗ₖ Y).submatrix f f := by
    ext ⟨b, x⟩ ⟨b', x'⟩
    simp [f, kronecker_apply, Matrix.one_apply, σ.apply_eq_iff_eq]
  have h2 : (U.submatrix f f)ᴴ * ((1 : Matrix β' β' ℂ) ⊗ₖ Y) * U.submatrix f f
      = (Uᴴ * ((1 : Matrix β β ℂ) ⊗ₖ Y) * U).submatrix f f := by
    rw [h1, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
  rw [h2, trR_submatrix, conjTranspose_submatrix, submatrix_mul_equiv, ntr_submatrix_equiv]
  exact hU Y hY

end Reindex

/-! ### Stacked gates -/

section StackFresh

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {d : ℕ}

variable (α β d) in
/-- `((a,b),x) ↦ (a,x,b)`. -/
def eqT : (α × β) × Fin d ≃ α × Fin d × β where
  toFun p := (p.1.1, p.2, p.1.2)
  invFun q := ((q.1, q.2.2), q.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

lemma gA_submatrix_eqT (X : Matrix (α × Fin d) (α × Fin d) ℂ) :
    (gA β X).submatrix (eqT α β d).symm (eqT α β d).symm = emb12 X := by
  ext ⟨a, x, b⟩ ⟨a', x', b'⟩
  exact gA_apply X a a' b b' x x'

lemma gB_submatrix_eqT (Y : Matrix (β × Fin d) (β × Fin d) ℂ) :
    (gB α Y).submatrix (eqT α β d).symm (eqT α β d).symm
      = emb23 (Y.submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)) := by
  ext ⟨a, x, b⟩ ⟨a', x', b'⟩
  rw [submatrix_apply, gB_apply, emb23_apply, submatrix_apply]
  exact mul_comm _ _

lemma one_kron_submatrix_eqT (Z : Matrix (Fin d) (Fin d) ℂ) :
    ((1 : Matrix (α × β) (α × β) ℂ) ⊗ₖ Z).submatrix (eqT α β d).symm (eqT α β d).symm
      = emb23 (ι := α) (Z ⊗ₖ (1 : Matrix β β ℂ)) := by
  ext ⟨a, x, b⟩ ⟨a', x', b'⟩
  simp only [submatrix_apply, kronecker_apply, emb23_apply, Matrix.one_apply, eqT,
    Equiv.coe_fn_symm_mk, Prod.mk.injEq]
  split_ifs <;> simp_all

lemma trR_eq_trMid (M : Matrix ((α × β) × Fin d) ((α × β) × Fin d) ℂ) :
    trR M = trMid (M.submatrix (eqT α β d).symm (eqT α β d).symm) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rfl

lemma trL_submatrix_comm (M : Matrix (β × Fin d) (β × Fin d) ℂ) :
    trL (M.submatrix (Equiv.prodComm (Fin d) β) (Equiv.prodComm (Fin d) β)) = trR M := by
  ext b b'
  simp [trL_apply, trR_apply]

variable [Nonempty α] [Nonempty β] [NeZero d]

/-- **lem:fresh, weak form, one step**: stacking a gate with constant `b` after a gate with
constant `a ≤ 1` gives the constant `1 - (1-a)(1-b)`. -/
theorem FreshC.stack (G : Gate α d) (H : Gate β d) {a b : ℝ} (ha : FreshC G.R a) (ha1 : a ≤ 1)
    (hb : FreshC H.R b) : FreshC (G.stack H).R (1 - (1 - a) * (1 - b)) := by
  intro Z hZ
  set e := eqT α β d
  set B := H.R.submatrix (Equiv.prodComm (Fin d) β) (Equiv.prodComm (Fin d) β)
  have hB : B * Bᴴ = 1 := by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, H.unit_right, submatrix_one_equiv]
  have hb' : ∀ Z : Matrix (Fin d) (Fin d) ℂ, trace Z = 0 →
      (ntr ((trL (Bᴴ * (Z ⊗ₖ (1 : Matrix β β ℂ)) * B))ᴴ
        * trL (Bᴴ * (Z ⊗ₖ (1 : Matrix β β ℂ)) * B))).re ≤ b * (ntr (Zᴴ * Z)).re := by
    intro Z hZ
    have h1 : Z ⊗ₖ (1 : Matrix β β ℂ) = ((1 : Matrix β β ℂ) ⊗ₖ Z).submatrix
        (Equiv.prodComm (Fin d) β) (Equiv.prodComm (Fin d) β) := by
      ext ⟨x, b⟩ ⟨x', b'⟩
      simp [kronecker_apply, mul_comm]
    rw [h1, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, trL_submatrix_comm]
    exact hb Z hZ
  have key : trR ((G.stack H).Rᴴ * ((1 : Matrix (α × β) (α × β) ℂ) ⊗ₖ Z) * (G.stack H).R)
      = trMid ((emb23 B * emb12 G.R)ᴴ * emb23 (ι := α) (Z ⊗ₖ (1 : Matrix β β ℂ))
          * (emb23 B * emb12 G.R)) := by
    rw [trR_eq_trMid, ← submatrix_mul_equiv _ _ _ (eqT α β d).symm,
      ← submatrix_mul_equiv _ _ _ (eqT α β d).symm, ← conjTranspose_submatrix,
      one_kron_submatrix_eqT, Gate.stack_R, ← submatrix_mul_equiv _ _ _ (eqT α β d).symm,
      gA_submatrix_eqT, gB_submatrix_eqT]
  rw [key]
  exact fresh_core G.R G.unit_right B hB ha ha1 hb' Z hZ

/-- The two registers of a stacked gate, swapped: `(G.stack H)^*` is the stacked gate of the
adjoints in the other order. -/
lemma stack_R_conjTranspose (G : Gate α d) (H : Gate β d) :
    (G.stack H).Rᴴ = ((H.dagger.stack G.dagger).R).submatrix
      (Equiv.prodCongr (Equiv.prodComm α β) (Equiv.refl _))
      (Equiv.prodCongr (Equiv.prodComm α β) (Equiv.refl _)) := by
  rw [Gate.stack_R, Gate.stack_R, conjTranspose_mul, gA_conjTranspose, gB_conjTranspose,
    ← submatrix_mul_equiv _ _ _ (Equiv.prodCongr (Equiv.prodComm α β) (Equiv.refl _))]
  congr 1

/-- The adjoint of a stacked gate: constant `1 - (1-a)(1-b)` from the constants of the
adjoints. -/
theorem FreshC.stack_conjTranspose (G : Gate α d) (H : Gate β d) {a b : ℝ}
    (ha : FreshC G.Rᴴ a) (hb : FreshC H.Rᴴ b) (hb1 : b ≤ 1) :
    FreshC (G.stack H).Rᴴ (1 - (1 - a) * (1 - b)) := by
  rw [stack_R_conjTranspose]
  have h := FreshC.stack H.dagger G.dagger hb hb1 ha
  rw [show 1 - (1 - b) * (1 - a) = 1 - (1 - a) * (1 - b) by ring] at h
  exact h.submatrix (Equiv.prodComm α β)

end StackFresh

/-! ### Powers of a gate -/

/-- **lem:fresh, weak form** (proof of thm:lax-family): if the gate `G` and its adjoint have
constant `p ∈ [0,1]`, the gate of `n` registers and its adjoint have constant
`α_n = 1 - (1-p)^n`. -/
theorem Gate.pow_fresh {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]
    (G : Gate α d) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hG : FreshC G.R p)
    (hG' : FreshC G.Rᴴ p) :
    ∀ n : ℕ, FreshC (G.pow n).R (1 - (1 - p) ^ n) ∧ FreshC (G.pow n).Rᴴ (1 - (1 - p) ^ n)
  | 0 => by
    have h0 : FreshC (1 : Matrix (Unit × Fin d) (Unit × Fin d) ℂ) 0 := by
      intro Y hY
      rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, trR_kron]
      simp [ntr, hY]
    rw [pow_zero, sub_self]
    refine ⟨h0, ?_⟩
    show FreshC (1 : Matrix (Unit × Fin d) (Unit × Fin d) ℂ)ᴴ 0
    rw [conjTranspose_one]
    exact h0
  | n + 1 => by
    obtain ⟨h1, h2⟩ := Gate.pow_fresh G hp0 hp1 hG hG' n
    have hn1 : 1 - (1 - p) ^ n ≤ 1 := by
      have : 0 ≤ (1 - p) ^ n := pow_nonneg (by linarith) n
      linarith
    have e : 1 - (1 - p) ^ (n + 1) = 1 - (1 - p) * (1 - (1 - (1 - p) ^ n)) := by ring
    rw [e, pow_succ']
    exact ⟨FreshC.stack G (G.pow n) hG hp1 h1, FreshC.stack_conjTranspose G (G.pow n) hG' h2 hn1⟩

/-! ### The gate of a Lax family -/

section Lax

variable {N n : ℕ} {S : Setting N n} {ι : ℕ → Type} [∀ s, Fintype (ι s)]
  [∀ s, DecidableEq (ι s)] [NeZero n]

/-- **The fresh constant of a Lax family** (lem:lf-fresh, (R7)): the zero-rapidity gate and its
adjoint `R^* = -R` have constant `p_s = min(1, C_fr/s²)`. -/
theorem lax_freshC (F : LaxData S ι) (hF1 : F.R1) (hF4 : F.R4) (h7 : F.R7) :
    ∃ Cfr : ℝ, 0 ≤ Cfr ∧ ∀ (s : ℕ) (hs : 1 ≤ s),
      FreshC (laxGate F hF1 s hs 0).R (min 1 (Cfr / (s : ℝ) ^ 2)) ∧
      FreshC (laxGate F hF1 s hs 0).Rᴴ (min 1 (Cfr / (s : ℝ) ^ 2)) := by
  obtain ⟨C, hC⟩ := h7
  refine ⟨max C 0, le_max_right _ _, fun s hs => ?_⟩
  have : Nonempty (ι s) := nonempty_aux F hF4 hs
  have hR : FreshC (laxGate F hF1 s hs 0).R (min 1 (max C 0 / (s : ℝ) ^ 2)) := by
    rcases min_choice 1 (max C 0 / (s : ℝ) ^ 2) with h | h <;> rw [h]
    · exact freshC_one (laxGate F hF1 s hs 0).unit_right
    · exact FreshC.mono (fun Y hY => hC s hs Y hY)
        (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  refine ⟨hR, ?_⟩
  have hneg : (laxGate F hF1 s hs 0).Rᴴ = -(laxGate F hF1 s hs 0).R := by
    rw [laxGate_R, laxR_eq, Rof_conjTranspose]; unfold Rof; simp
  rw [hneg]
  exact hR.neg

end Lax

end Kpz.Rows
