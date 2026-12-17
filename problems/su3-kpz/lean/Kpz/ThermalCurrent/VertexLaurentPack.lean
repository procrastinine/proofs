import Kpz.ThermalCurrent.VertexLaurentRecurrence

/-!
# Flattening a table of matrix coefficients

At a fixed choice of widths each table is an operator on a tensor
product. Its physical matrix entries are the earlier register blocks.
We use the ordinary normalized trace on this product.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Profile
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent.Laurent

universe u

variable {I : Type u} {α β : I → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [∀ i, Nonempty (β i)]
    {d N k l n m p : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Lax Kpz.ThermalTransport.Auxiliary

variable {B : ∀ i, Series (α i) d} {M : Exchange α β}
    {X Y Z : Family (Pair α β)} {ε : Scale I}

variable {τ : Scale I} {J : Noise τ β N} {P Q : Data α N}

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {A L : Table α ι} {R S : Table β ι}
    {U W H : Table (Pair α β) ι}

variable {D E : Fin N → Mat ι} {c : I → ℂ}

variable {T : Fin N → Family α} {V₀ : Fin N → Mat (Fin d)} {R₀ : Table β (Fin d)} {c₀ : I → ℂ}

variable {χ u v : ℝ} {t : I} {w : List (Index d)}

def pack (t : I) : Table α ι →ₐ[ℂ] Mat (α t × ι) where
  toFun A := Matrix.of fun i j => A i.2 j.2 t i.1 j.1
  map_one' := by
    ext ⟨a,i⟩ ⟨b,j⟩
    by_cases hij : i = j <;> by_cases hab : a = b <;> simp [Matrix.one_apply,hij,hab]
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' A L := by
    ext ⟨a,i⟩ ⟨b,j⟩
    simp only [Matrix.of_apply,Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_apply,
      Matrix.sum_apply,Pi.mul_apply]
    rw [Finset.sum_comm]
  commutes' z := by
    ext ⟨a,i⟩ ⟨b,j⟩
    by_cases hij : i = j <;> by_cases hab : a = b <;>
      simp [Algebra.algebraMap_eq_smul_one,Matrix.one_apply,hij,hab]

def table (A : ∀ t, Mat (α t × ι)) : Table α ι :=
  Matrix.of fun i j t => blkM (A t) i j

lemma pack_table (A : ∀ t, Mat (α t × ι)) (t : I) : pack t (table A) = A t := rfl

lemma pack_block (A : Table α ι) (t : I) (i j : ι) : blkM (pack t A) i j = A i j t := rfl

lemma pack_ext {A L : Table α ι} (h : ∀ t, pack t A = pack t L) : A = L := by
  ext i j : 1
  exact funext fun t => congrArg (fun X => blkM X i j) (h t)

lemma pack_star (t : I) (A : Table α ι) : pack t (star A) = (pack t A)ᴴ := rfl

lemma pack_scale (t : I) (z : I → ℂ) (A : Table α ι) : pack t (z • A) = z t • pack t A := rfl

lemma pack_fixed (t : I) (X : Mat ι) : pack t (fixed α X) = siteHom (α t) ι X := by
  apply blkM_ext
  intro i j
  rw [pack_block,fixed_apply,siteHom_apply,blkM_kron]
  rfl

lemma pack_scalar (t : I) (Z : Family α) :
    pack t (Matrix.scalar ι Z) = auxHom (α t) ι (Z t) := by
  apply blkM_ext
  intro i j
  rw [pack_block,Matrix.scalar_apply,Matrix.diagonal_apply,auxHom_apply,blkM_kron,
    Matrix.one_apply]
  split <;> simp

lemma pack_bead (t : I) (Z : Family α) (X : Mat ι) :
    pack t (bead Z X) = Z t ⊗ₖ X := by
  apply blkM_ext
  intro i j
  rw [pack_block,bead_entry,fixed_apply,mul_smul_comm,mul_one,blkM_kron]
  rfl

lemma pack_single (t : I) (Z : Family α) (a b : ι) :
    pack t (Matrix.single a b Z) = Z t ⊗ₖ Matrix.single a b 1 := by
  rw [← bead_single,pack_bead]

lemma pack_crossed (t : I) (U : Table (Pair α β) ι) :
    pack t (crossed M U) = auxHom (α t × β t) ι (M.U t) *
      pack t U * (auxHom (α t × β t) ι (M.U t))ᴴ := by
  apply blkM_ext
  intro i j
  rw [conjTranspose_auxHom,auxHom_apply,auxHom_apply,blkM_mul_kron,blkM_kron_mul]
  rfl

lemma pack_ntr (t : I) (A : Table α ι) :
    ntr (pack t A) = (Fintype.card ι:ℂ)⁻¹ * ∑ i, ntr (A i i t) := by
  have he : Matrix.trace (pack t A) = ∑ i, Matrix.trace (A i i t) := by
    simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    rfl
  simp only [ntr,he,Fintype.card_prod,Nat.cast_mul,_root_.mul_inv_rev,← Finset.mul_sum,
    mul_assoc]

lemma traceOut_ntr (t : I) (X : Family (Pair α β)) :
    ntr (traceOut X t) = ntr (X t) := by
  change ntr (contract (1:Mat (β t)) (X t)) = _
  rw [contract_eq,map_one,Matrix.one_mul,ntr,ntr,trace_eq_card_mul_trR (X t),
    Fintype.card_prod,Nat.cast_mul]
  have hc : (Fintype.card (β t):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [_root_.mul_inv_rev,mul_comm (Fintype.card (β t):ℂ)⁻¹,mul_assoc,
    ←mul_assoc (Fintype.card (β t):ℂ)⁻¹,inv_mul_cancel₀ hc,one_mul]

lemma ntr_traceOut (t : I) (U : Table (Pair α β) ι) :
    ntr (pack t (traceOut.mapMatrix U)) = ntr (pack t U) := by
  rw [pack_ntr,pack_ntr]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact traceOut_ntr t (U i i)

lemma ntr_earlier (t : I) (A : Table α ι) :
    ntr (pack t (earlierTable β A)) = ntr (pack t A) := by
  rw [pack_ntr,pack_ntr]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change ntr ((A i i t) ⊗ₖ (1:Mat (β t))) = _
  rw [ntr_kronecker,ntr_one,mul_one]

end Kpz.ThermalCurrent.Laurent
