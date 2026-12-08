import Kpz.CurrentBound.Fresh

/-!
# `Kpz.Rows.Finite` infrastructure: embeddings of matrix algebras and the register-site model

* `embA e` — for `e : ι ≃ κ × ν`, the algebra map `M ↦ (M ⊗ 1)` reindexed along `e`
  (`Matrix κ κ ℂ → Matrix ι ι ℂ`); trace `Tr(embA e M) = |ν| Tr M`.
* `kron_decomp` — every matrix on `α × β` is a combination of `(M ⊗ 1)(1 ⊗ Y)`.
* `Rop_map`, `Rop_congr`, `comm_Rop` — the Lax operator commutes with algebra maps, depends only
  on the generators and units, and commutes with everything commuting with them.
* The model `BigR d s n r = Reg d s n × Cfg d r`: `n` auxiliary registers `Aux_s` and `r` sites.
  `Lb k` (generators of register `k`), `Ub j` (units of site `j`), `Vb k` (units of register
  `k`), `Rb k j = R^{(k)}_j(0)`.
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker

namespace Kpz.Rows.Finite

open Kpz.CurrentBound

open Kpz.Lax

/-! ### Generic embeddings -/

section Gen

variable {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ν]
  [DecidableEq ν]

/-- `M ↦ M ⊗ 1`, reindexed along `e : ι ≃ κ × ν`. -/
def embA (e : ι ≃ κ × ν) : Matrix κ κ ℂ →ₐ[ℂ] Matrix ι ι ℂ :=
  (Matrix.reindexAlgEquiv ℂ ℂ e.symm).toAlgHom.comp (auxHom κ ν)

lemma embA_apply (e : ι ≃ κ × ν) (M : Matrix κ κ ℂ) (i j : ι) :
    embA e M i j = M (e i).1 (e j).1 * (if (e i).2 = (e j).2 then 1 else 0) := by
  simp only [embA, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Equiv.symm_symm, submatrix_apply,
    auxHom_apply, kroneckerMap_apply, Matrix.one_apply]

lemma trace_submatrix_equiv {μ : Type*} [Fintype μ] (e : ι ≃ μ) (M : Matrix μ μ ℂ) :
    trace (M.submatrix e e) = trace M := by
  unfold Matrix.trace
  simp only [diag_apply, submatrix_apply]
  exact Equiv.sum_comp e (fun k => M k k)

lemma trace_embA (e : ι ≃ κ × ν) (M : Matrix κ κ ℂ) :
    trace (embA e M) = (Fintype.card ν : ℂ) * trace M := by
  simp only [embA, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Equiv.symm_symm]
  rw [trace_submatrix_equiv, auxHom_apply, trace_kronecker, trace_one, mul_comm]

lemma conjTranspose_embA (e : ι ≃ κ × ν) (M : Matrix κ κ ℂ) :
    (embA e M)ᴴ = embA e Mᴴ := by
  simp only [embA, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Equiv.symm_symm, conjTranspose_submatrix,
    ← conjTranspose_auxHom]

end Gen

/-! ### Kronecker decomposition -/

section Kron

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma single_prod (i j : α) (a b : β) :
    Matrix.single (i, a) (j, b) (1 : ℂ)
      = auxHom α β (Matrix.single i j 1) * siteHom α β (Matrix.single a b 1) := by
  rw [auxHom_apply, siteHom_apply, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    single_kronecker_single, mul_one]

lemma kron_decomp (Z : Matrix (α × β) (α × β) ℂ) :
    Z = ∑ i, ∑ j, ∑ a, ∑ b, Z (i, a) (j, b) •
      (auxHom α β (Matrix.single i j 1) * siteHom α β (Matrix.single a b 1)) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single Z]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← single_prod, Matrix.smul_single, smul_eq_mul, mul_one]

/-- Two algebra maps out of `Matrix (α × β)` agree if they agree on `M ⊗ 1` and `1 ⊗ Y`. -/
lemma algHom_ext_kron {B : Type*} [Ring B] [Algebra ℂ B]
    (f g : Matrix (α × β) (α × β) ℂ →ₐ[ℂ] B)
    (h1 : ∀ M, f (auxHom α β M) = g (auxHom α β M))
    (h2 : ∀ Y, f (siteHom α β Y) = g (siteHom α β Y)) (Z : Matrix (α × β) (α × β) ℂ) :
    f Z = g Z := by
  rw [kron_decomp Z]
  simp only [map_sum, map_smul, map_mul, h1, h2]

/-- A property of `f Z` that holds on the images of `M ⊗ 1` times `1 ⊗ Y` and is closed under
sums and scalar multiples holds for all `Z`. -/
lemma kron_induction {B : Type*} [Ring B] [Algebra ℂ B] (f : Matrix (α × β) (α × β) ℂ →ₐ[ℂ] B)
    (P : B → Prop) (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (c : ℂ) x, P x → P (c • x))
    (hgen : ∀ M Y, P (f (auxHom α β M) * f (siteHom α β Y))) (Z : Matrix (α × β) (α × β) ℂ) :
    P (f Z) := by
  rw [kron_decomp Z]
  simp only [map_sum, map_smul, map_mul]
  refine Finset.sum_induction _ P hadd h0 fun i _ => ?_
  refine Finset.sum_induction _ P hadd h0 fun j _ => ?_
  refine Finset.sum_induction _ P hadd h0 fun a _ => ?_
  refine Finset.sum_induction _ P hadd h0 fun b _ => ?_
  exact hsmul _ _ (hgen _ _)

end Kron

/-! ### The Lax operator under algebra maps -/

section LaxMap

variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] {d s : ℕ}

lemma Rop_map (L : GlRel A d s) (U : MU A (Fin d)) (f : A →ₐ[ℂ] B) (u : ℝ) :
    Rop (L.map f) (U.map f) u = f (Rop L U u) := by
  simp only [Rop, Zop, Xop, MU.blk, GlRel.map_g, MU.map_E, map_smul, map_add, map_sub, map_one,
    map_sum, map_mul]

lemma Rop_congr {L L' : GlRel A d s} {U U' : MU A (Fin d)} (hL : ∀ a b, L.g a b = L'.g a b)
    (hU : ∀ a b, U.E a b = U'.E a b) (u : ℝ) : Rop L U u = Rop L' U' u := by
  simp only [Rop, Zop, Xop, MU.blk, hL, hU]

lemma comm_Rop {L : GlRel A d s} {U : MU A (Fin d)} {x : A} (hg : ∀ a b, Commute x (L.g a b))
    (hE : ∀ a b, Commute x (U.E a b)) (u : ℝ) : Commute x (Rop L U u) := by
  unfold Rop Zop Xop MU.blk
  refine Commute.smul_right (Commute.add_right ((Commute.one_right x).smul_right _)
    (Commute.smul_right (Commute.sub_right ?_ ((Commute.one_right x).smul_right _)) _)) _
  exact Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
    (hg b a).mul_right (hE a b)

lemma MU.comm_zero {n : Type*} [Fintype n] [DecidableEq n] (U : MU A n) : U.Comm 0 :=
  fun a b => by rw [zero_mul, mul_zero]

lemma MU.ptr_congr {n : Type*} [Fintype n] [DecidableEq n] {U U' : MU A n}
    (h : ∀ a b, U.E a b = U'.E a b) (x : A) : U.ptr x = U'.ptr x := by
  unfold MU.ptr; simp only [h]

end LaxMap

/-! ### The register–site model -/

section Model

variable (d s n r : ℕ)

/-- Basis of `Aux_s^{⊗n} ⊗ (ℂ^d)^{⊗r}`. -/
abbrev BigR : Type := Reg d s n × Cfg d r

/-- Operators on `Aux_s^{⊗n} ⊗ (ℂ^d)^{⊗r}`. -/
abbrev MR : Type := Matrix (BigR d s n r) (BigR d s n r) ℂ

end Model

variable {d s n r : ℕ}

/-- Operators of register `k`. -/
def regB (k : Fin n) : Matrix (SymIdx d s) (SymIdx d s) ℂ →ₐ[ℂ] MR d s n r :=
  (auxHom (Reg d s n) (Cfg d r)).comp (locAlg (d := mA d s) k)

lemma regB_apply (k : Fin n) (M : Matrix (SymIdx d s) (SymIdx d s) ℂ) :
    regB (r := r) k M = auxHom (Reg d s n) (Cfg d r) (loc k M) := rfl

/-- The `Sym^s` generators of register `k`. -/
def Lb (k : Fin n) : GlRel (MR d s n r) d s := (symRep d s).map (regB k)

/-- The matrix units of site `j`. -/
def Ub (j : Fin r) : MU (MR d s n r) (Fin d) := (siteMU j).map (siteHom (Reg d s n) (Cfg d r))

/-- The matrix units of register `k`. -/
def Vb (k : Fin n) : MU (MR d s n r) (Fin (mA d s)) :=
  (siteMU (d := mA d s) k).map (auxHom (Reg d s n) (Cfg d r))

/-- The gate `R^{(k)}_j = R(0)` of register `k` and site `j`. -/
def Rb (k : Fin n) (j : Fin r) : MR d s n r := Rop (Lb k) (Ub j) 0

lemma Lb_g (k : Fin n) (a b : Fin d) :
    (Lb (r := r) k).g a b = auxHom (Reg d s n) (Cfg d r) (loc k ((symRep d s).g a b)) := rfl

lemma Ub_E (j : Fin r) (a b : Fin d) :
    (Ub (d := d) (s := s) (n := n) j).E a b = siteHom (Reg d s n) (Cfg d r) (loc j (eu a b)) := rfl

lemma Vb_E (k : Fin n) (x y : Fin (mA d s)) :
    (Vb (d := d) (s := s) (r := r) k).E x y = auxHom (Reg d s n) (Cfg d r) (loc k (eu x y)) := rfl

lemma Lb_star (k : Fin n) : StarG (Lb (d := d) (s := s) (r := r) k) := by
  intro a b
  rw [Lb_g, Lb_g, star_auxHom, conjTranspose_loc, symRep_star]

lemma Ub_star (j : Fin r) : StarU (Ub (d := d) (s := s) (n := n) j) := by
  intro a b
  rw [Ub_E, Ub_E, star_siteHom, conjTranspose_loc, conjTranspose_eu]

lemma Ub_Star (j : Fin r) : (Ub (d := d) (s := s) (n := n) j).Star := fun a b => Ub_star j a b

lemma Vb_Star (k : Fin n) : (Vb (d := d) (s := s) (r := r) k).Star := by
  intro x y
  rw [Vb_E, Vb_E, conjTranspose_auxHom, conjTranspose_loc, conjTranspose_eu]

lemma Lb_comm (k : Fin n) (j : Fin r) : CommU (Lb (d := d) (s := s) k) (Ub j) := by
  intro a b x y
  rw [Lb_g, Ub_E]; exact aux_site_comm _ _

lemma Rb_unitary (k : Fin n) (j : Fin r) :
    (Rb (d := d) (s := s) k j)ᴴ * Rb k j = 1 ∧ Rb (d := d) (s := s) k j * (Rb k j)ᴴ = 1 :=
  ⟨star_R_mul_R (Lb_star k) (Ub_star j) (Lb_comm k j) 0,
    R_mul_star_R (Lb_star k) (Ub_star j) (Lb_comm k j) 0⟩

/-- Gates of different registers at different sites commute. -/
lemma Rb_comm {k k' : Fin n} {j j' : Fin r} (hk : k ≠ k') (hj : j ≠ j') :
    Commute (Rb (d := d) (s := s) k j) (Rb k' j') := by
  have h1 : ∀ a b, Commute (Rb k j) ((Lb (d := d) (s := s) (r := r) k').g a b) := by
    intro a b
    refine Commute.symm <| comm_Rop (fun c e => ?_) (fun c e => ?_) 0
    · rw [Lb_g, Lb_g]
      show _ * _ = _ * _
      rw [← map_mul, ← map_mul, loc_comm (Ne.symm hk)]
    · rw [Lb_g, Ub_E]; exact aux_site_comm _ _
  have h2 : ∀ a b, Commute (Rb k j) ((Ub (d := d) (s := s) (n := n) j').E a b) := by
    intro a b
    refine Commute.symm <| comm_Rop (fun c e => ?_) (fun c e => ?_) 0
    · rw [Lb_g, Ub_E]; exact (aux_site_comm _ _).symm
    · rw [Ub_E, Ub_E]
      show _ * _ = _ * _
      rw [← map_mul, ← map_mul, loc_comm (Ne.symm hj)]
  exact comm_Rop h1 h2 0

end Kpz.Rows.Finite
