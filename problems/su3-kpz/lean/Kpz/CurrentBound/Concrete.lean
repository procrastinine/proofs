import Kpz.CurrentBound.Duhamel
import Kpz.Lax.Model

/-!
# The concrete model `Aux_s ⊗ (ℂ^d)^{⊗r}`

`Aux_s = Sym^s ℂ^d` (orthonormal basis `SymIdx d s`, generators `symRep`), the sites
`(ℂ^d)^{⊗r}` (`Cfg d r`), and their tensor product realized by Kronecker products:
`Big d s r = SymIdx d s × Cfg d r`, `M ↦ M ⊗ 1` (`auxHom`), `Y ↦ 1 ⊗ Y` (`siteHom`).

* `Fc d s r : Frame (Big d s r) d r (SymIdx d s)` — the frame of the block estimate.
* `ptrA` — the normalized partial trace `τ_A` over `Aux_s`; `Fc.V.ptr = siteHom ∘ ptrA`.
* `Rc j = R(0)` at site `j` (eq:R), `UI = R_{r-1} ⋯ R_0` (larger `j` to the left), and the
  zero-rapidity channel `chanI Y = τ_A(U_I^*(1 ⊗ Y)U_I)` (eq:finite-channel); more generally
  `chanG G` with the gates at the sites of `G` only.  `chan_site`:
  `Fc.chan G (1 ⊗ Y) = 1 ⊗ chanG G Y`.
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker

namespace Kpz.Lax

section Maps

variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]

/-- A system of matrix units pushed forward along an algebra homomorphism. -/
def MU.map {n : Type*} [Fintype n] [DecidableEq n] (U : MU A n) (f : A →ₐ[ℂ] B) : MU B n where
  E a b := f (U.E a b)
  mul_E a b c e := by
    rw [← map_mul, U.mul_E]; split_ifs <;> simp
  sum_E := by rw [← map_sum, U.sum_E, map_one]

lemma MU.map_E {n : Type*} [Fintype n] [DecidableEq n] (U : MU A n) (f : A →ₐ[ℂ] B) (a b : n) :
    (U.map f).E a b = f (U.E a b) := rfl

/-- `GlRel` pushed forward along an algebra homomorphism. -/
def GlRel.map {d s : ℕ} (L : GlRel A d s) (f : A →ₐ[ℂ] B) : GlRel B d s where
  g a b := f (L.g a b)
  comm a b c e := by
    rw [← map_mul, ← map_mul, ← map_sub, L.comm]; split_ifs <;> simp
  rank1 a b c e := by
    rw [← map_mul, ← map_mul, ← map_sub, L.rank1]; split_ifs <;> simp
  tr := by rw [← map_sum, L.tr, map_smul, map_one]

lemma GlRel.map_g {d s : ℕ} (L : GlRel A d s) (f : A →ₐ[ℂ] B) (a b : Fin d) :
    (L.map f).g a b = f (L.g a b) := rfl

end Maps

end Kpz.Lax

namespace Kpz.CurrentBound

open Kpz.Lax

/-- The standard matrix units of `M_n(ℂ)`. -/
def stdMU (n : Type*) [Fintype n] [DecidableEq n] : MU (Matrix n n ℂ) n where
  E a b := Matrix.single a b 1
  mul_E a b c e := by
    split_ifs with h
    · subst h; rw [single_mul_single_same, mul_one]
    · exact single_mul_single_of_ne (c := (1 : ℂ)) a b c h 1
  sum_E := by
    ext i j
    rw [Matrix.sum_apply, Finset.sum_eq_single i]
    · simp [Matrix.single, Matrix.one_apply]
    · intro b _ hb; simp [Matrix.single, hb]
    · simp

lemma stdMU_E {n : Type*} [Fintype n] [DecidableEq n] (a b : n) :
    (stdMU n).E a b = Matrix.single a b 1 := rfl

lemma conjTranspose_single_one {n : Type*} [DecidableEq n] (a b : n) :
    (Matrix.single a b (1 : ℂ))ᴴ = Matrix.single b a 1 := by
  ext i j
  simp only [conjTranspose_apply, Matrix.single, of_apply]
  by_cases h1 : a = j <;> by_cases h2 : b = i <;> simp [h1, h2]

section Kron

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma conjTranspose_kron (M : Matrix α α ℂ) (N : Matrix β β ℂ) : (M ⊗ₖ N)ᴴ = Mᴴ ⊗ₖ Nᴴ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [kronecker_apply, conjTranspose_apply]

variable (α β) in
/-- `M ↦ M ⊗ 1`. -/
def auxHom : Matrix α α ℂ →ₐ[ℂ] Matrix (α × β) (α × β) ℂ where
  toFun M := M ⊗ₖ (1 : Matrix β β ℂ)
  map_one' := one_kronecker_one
  map_mul' M N := by rw [← mul_kronecker_mul, Matrix.mul_one]
  map_zero' := zero_kronecker _
  map_add' M N := add_kronecker _ _ _
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [smul_kronecker, one_kronecker_one]

variable (α β) in
/-- `Y ↦ 1 ⊗ Y`. -/
def siteHom : Matrix β β ℂ →ₐ[ℂ] Matrix (α × β) (α × β) ℂ where
  toFun Y := (1 : Matrix α α ℂ) ⊗ₖ Y
  map_one' := one_kronecker_one
  map_mul' M N := by rw [← mul_kronecker_mul, Matrix.mul_one]
  map_zero' := kronecker_zero _
  map_add' M N := kronecker_add _ _ _
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [kronecker_smul, one_kronecker_one]

lemma auxHom_apply (M : Matrix α α ℂ) : auxHom α β M = M ⊗ₖ (1 : Matrix β β ℂ) := rfl

lemma siteHom_apply (Y : Matrix β β ℂ) : siteHom α β Y = (1 : Matrix α α ℂ) ⊗ₖ Y := rfl

lemma aux_site_comm (M : Matrix α α ℂ) (Y : Matrix β β ℂ) :
    auxHom α β M * siteHom α β Y = siteHom α β Y * auxHom α β M := by
  rw [auxHom_apply, siteHom_apply, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

lemma star_auxHom (M : Matrix α α ℂ) : star (auxHom α β M) = auxHom α β Mᴴ := by
  rw [star_eq_conjTranspose, auxHom_apply, auxHom_apply, conjTranspose_kron, conjTranspose_one]

lemma star_siteHom (Y : Matrix β β ℂ) : star (siteHom α β Y) = siteHom α β Yᴴ := by
  rw [star_eq_conjTranspose, siteHom_apply, siteHom_apply, conjTranspose_kron, conjTranspose_one]

lemma conjTranspose_siteHom (Y : Matrix β β ℂ) : (siteHom α β Y)ᴴ = siteHom α β Yᴴ :=
  star_siteHom Y

lemma conjTranspose_auxHom (M : Matrix α α ℂ) : (auxHom α β M)ᴴ = auxHom α β Mᴴ :=
  star_auxHom M

/-- The normalized partial trace `τ_A` over the first factor. -/
def ptrA (M : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ :=
  fun c c' => (Fintype.card α : ℂ)⁻¹ * ∑ a, M (a, c) (a, c')

/-- `τ_A` as a linear map. -/
def ptrAL : Matrix (α × β) (α × β) ℂ →ₗ[ℂ] Matrix β β ℂ where
  toFun := ptrA
  map_add' x y := by
    ext c c'; simp only [ptrA, Matrix.add_apply, Finset.sum_add_distrib, mul_add]
  map_smul' a x := by
    ext c c'
    simp only [ptrA, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro _ _; ring

lemma ptrAL_apply (M : Matrix (α × β) (α × β) ℂ) : ptrAL M = ptrA M := rfl

lemma single_kron_mul_mul (a b : α) (M : Matrix (α × β) (α × β) ℂ) (i i' : α) (c c' : β) :
    (auxHom α β (Matrix.single a b 1) * M * auxHom α β (Matrix.single b a 1)) (i, c) (i', c')
      = if a = i ∧ a = i' then M (b, c) (b, c') else 0 := by
  simp only [auxHom_apply, Matrix.mul_apply, kronecker_apply, Fintype.sum_prod_type,
    Matrix.single, of_apply, Matrix.one_apply]
  by_cases h1 : a = i <;> by_cases h2 : a = i' <;>
    simp [h1, h2, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_ite, ite_mul]

lemma stdMU_ptr (M : Matrix (α × β) (α × β) ℂ) :
    ((stdMU α).map (auxHom α β)).ptr M = siteHom α β (ptrA M) := by
  ext ⟨i, c⟩ ⟨i', c'⟩
  simp only [MU.ptr, MU.map_E, stdMU_E, Matrix.smul_apply, Matrix.sum_apply, single_kron_mul_mul,
    siteHom_apply, kronecker_apply, Matrix.one_apply, ptrA, smul_eq_mul]
  by_cases h : i = i'
  · subst h
    simp only [and_self, if_true, one_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · simp only [if_neg h, zero_mul]
    rw [Finset.sum_eq_zero]
    · simp
    · intro a _
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact h (h1.symm.trans h2)

lemma hn_sq_siteHom (Y : Matrix β β ℂ) :
    hn (siteHom α β Y) ^ 2 = (Fintype.card α : ℝ) * hn Y ^ 2 := by
  rw [hn_sq, hn_sq, conjTranspose_siteHom, ← map_mul, siteHom_apply, trace_kronecker,
    trace_one]
  simp

lemma hn_siteHom (Y : Matrix β β ℂ) :
    hn (siteHom α β Y) = Real.sqrt (Fintype.card α) * hn Y := by
  rw [← Real.sqrt_sq (hn_nonneg _), hn_sq_siteHom, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (hn_nonneg _)]

lemma siteHom_injective [Nonempty α] : Function.Injective (siteHom α β) := by
  intro Y Y' h
  obtain ⟨a⟩ := ‹Nonempty α›
  ext c c'
  have := congrFun (congrFun h (a, c)) (a, c')
  simpa [siteHom_apply, kronecker_apply] using this

end Kron

/-! ### The frame -/

variable (d s r : ℕ)

/-- `Aux_s ⊗ (ℂ^d)^{⊗r}`. -/
abbrev Big := SymIdx d s × Cfg d r

/-- The generators of `gl(d)` on `Aux_s`, acting on `Aux_s ⊗ (ℂ^d)^{⊗r}`. -/
def Lc : GlRel (Matrix (Big d s r) (Big d s r) ℂ) d s := (symRep d s).map (auxHom _ _)

/-- The matrix units of site `j`. -/
def Uc (j : Fin r) : MU (Matrix (Big d s r) (Big d s r) ℂ) (Fin d) :=
  (siteMU j).map (siteHom _ _)

variable {d s r}

lemma Lc_star : StarG (Lc d s r) := fun a b => by
  unfold Lc; rw [GlRel.map_g, GlRel.map_g, star_auxHom, symRep_star]

lemma Uc_star (j : Fin r) : StarU (Uc d s r j) := fun a b => by
  unfold Uc; rw [MU.map_E, MU.map_E, star_siteHom, siteMU_star]

lemma Lc_Uc (j : Fin r) : CommU (Lc d s r) (Uc d s r j) := fun a b x y => by
  unfold Lc Uc; rw [GlRel.map_g, MU.map_E]; exact aux_site_comm _ _

lemma Uc_commutes {i j : Fin r} (hij : i ≠ j) : (Uc d s r i).Commutes (Uc d s r j) :=
  fun a b c e => by
    unfold Uc
    rw [MU.map_E, MU.map_E, ← map_mul, ← map_mul, siteMU_E, siteMU_E, loc_comm hij]

lemma Uc_comm_R {j k : Fin r} (hjk : j ≠ k) : (Uc d s r j).Comm (Rop (Lc d s r) (Uc d s r k) 0) := by
  have hE : ∀ x y, (Uc d s r j).Comm ((Uc d s r k).E x y) :=
    fun x y a b => (Uc_commutes hjk a b x y).symm
  have hX : (Uc d s r j).Comm (Xop (Lc d s r) (Uc d s r k)) := by
    unfold Xop MU.blk
    exact (Uc d s r j).comm_sum _ fun x _ => (Uc d s r j).comm_sum _ fun y _ =>
      (Uc d s r j).comm_mul (Lc_Uc j y x) (hE x y)
  unfold Rop Zop
  exact (Uc d s r j).comm_smul _ ((Uc d s r j).comm_add
    ((Uc d s r j).comm_smul _ (Uc d s r j).comm_one)
    ((Uc d s r j).comm_smul _ ((Uc d s r j).comm_sub hX
      ((Uc d s r j).comm_smul _ (Uc d s r j).comm_one))))

variable (d s r)

/-- The concrete frame of the block estimate: lem:create for `Sym^s ℂ^d`, with
`ka D = √(2c(D)/(dW₀))` and `cdeg D = c(D)/(dW₀)`. -/
def Fc [NeZero d] : Frame (Big d s r) d r (SymIdx d s) where
  U := Uc d s r
  V := (stdMU (SymIdx d s)).map (auxHom _ _)
  R j := Rop (Lc d s r) (Uc d s r j) 0
  hU j := star_U (Uc_star j)
  hUU _ _ hij := Uc_commutes hij
  hV a b := by
    rw [MU.map_E, MU.map_E, conjTranspose_auxHom, stdMU_E, stdMU_E, conjTranspose_single_one]
  hVU j a b c e := by
    unfold Uc; rw [MU.map_E, MU.map_E]; exact aux_site_comm _ _
  R_unitary k := R0_unitary Lc_star (Uc_star k) (Lc_Uc k)
  R_star k := by rw [← star_eq_conjTranspose]; exact star_R0 Lc_star (Uc_star k) (Lc_Uc k)
  comm_R hjk := Uc_comm_R hjk
  deg := (Lc d s r).deg
  deg_mono _ _ h := GlRel.deg_mono h
  deg_zero z hz a b := by
    unfold Lc
    rw [GlRel.map_g]
    have hM : ∀ M : Matrix (SymIdx d s) (SymIdx d s) ℂ,
        auxHom (SymIdx d s) (Cfg d r) M * z = z * auxHom (SymIdx d s) (Cfg d r) M := by
      intro M
      have e : auxHom (SymIdx d s) (Cfg d r) M
          = ∑ i, ∑ j, M i j • ((stdMU (SymIdx d s)).map (auxHom _ _)).E i j := by
        conv_lhs => rw [Matrix.matrix_eq_sum_single M]
        simp only [map_sum, MU.map_E, stdMU_E]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
      rw [e, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, hz i j]
    exact hM _
  ptr_deg j D _ hY := ptr_mem_deg (Lc_Uc j) D hY
  Phi_deg j _ _ hY := create_deg Lc_star (Uc_star j) (Lc_Uc j) hY
  idb_deg j D Y hY hYU := by
    rw [(create_c Lc_star (Uc_star j) (Lc_Uc j) D hY hYU).1]
    exact Submodule.sub_mem _ hY (Submodule.smul_mem _ _ (GlRel.cas_mem_deg hY))
  ka D := Real.sqrt (2 * (GlRel.cD d D : ℝ) / ((d : ℝ) * W0 s))
  ka_nonneg _ := Real.sqrt_nonneg _
  ka_mono D D' h := by
    have hW := W0_pos s
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (by positivity))
    have : (GlRel.cD d D : ℝ) ≤ GlRel.cD d D' := by exact_mod_cast GlRel.cD_mono h
    linarith
  create j D Y hY hYU := by
    have hW := W0_pos s
    refine hn_le_of_sq_le (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt (by positivity)]
    exact create_a Lc_star (Uc_star j) (Lc_Uc j) D hY hYU
  cdeg D := (GlRel.cD d D : ℝ) / ((d : ℝ) * W0 s)
  cdeg_nonneg _ := by have hW := W0_pos s; positivity
  cdeg_mono D D' h := by
    have hW := W0_pos s
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast GlRel.cD_mono h
  idb j D Y hY hYU := by
    obtain ⟨h1, h2⟩ := create_c Lc_star (Uc_star j) (Lc_Uc j) D hY hYU
    rw [h1, sub_sub_cancel_left, hn_neg]; exact h2

lemma Fc_R [NeZero d] (j : Fin r) : (Fc d s r).R j = Rop (Lc d s r) (Uc d s r j) 0 := rfl

lemma Fc_U [NeZero d] (j : Fin r) : (Fc d s r).U j = Uc d s r j := rfl

lemma Fc_kap [NeZero d] (D : ℕ) : (Fc d s r).kap D = kap d s D := rfl

lemma Fc_cdeg [NeZero d] (D : ℕ) :
    (Fc d s r).cdeg D = (GlRel.cD d D : ℝ) / ((d : ℝ) * W0 s) := rfl

end Kpz.CurrentBound
