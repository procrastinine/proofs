import Kpz.Rows.RowK
import Kpz.Rows.Finite.Commute

/-!
# Commutation of rows from an interchange relation (prop:rows-commute)

prop:rows-commute at zero rapidity, for the rows of two arbitrary unitary gates
`R_A` on `Aux ⊗ ℂ^d` and `R_B` on `B ⊗ ℂ^d`. The proof in the manuscript uses lem:interchange
only through `𝖱 R_A R_B 𝖱^* = R_B R_A` for a unitary `𝖱` on `Aux ⊗ B`; for a two-eigenvalue Lax
family this is (R3) at `u = 0`, since `R_s(0) = iZ_s/√W_s` (proof of thm:lax-family).

* `TcU_comp`, `TcU_comp'`: `𝒯^A_I 𝒯^B_I Y = (τ_A ⊗ τ_B)(𝐔^*(1 ⊗ Y)𝐔)` with `𝐔 = U^B_I U^A_I`
  (and the same with `A`, `B` exchanged), on the space `(Aux × B) × (ℂ^d)^{⊗r}`.
* `TcU_comm_of_interchange`: the finite channels commute, given the one-site interchange
  relation (the train argument of the proof of prop:rows-commute).
* `Trow_comm_of_TcU`: the rows commute on `ℋ` (local vectors are dense).
* `lax_interchange`: the one-site relation for `R_s(0)`, `R_t(0)` from (R3).
* `lax_Trow_comm`: **`T_s T_t = T_t T_s` on `ℋ`** for a Lax family;
  `Tf_comm_of_fibred`: the fibre form (field `T_comm`), once `T_t` and `T_t^*` are fibred.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Matrix Finset Kpz.Lax
open scoped Kronecker InnerProductSpace ComplexConjugate

namespace Kpz.Rows

open Kpz.CurrentBound Kpz.Fibre Kpz.Rows.Finite Kpz.Setting

/-! ### Two auxiliary spaces -/

section Two

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {d r : ℕ}

variable (α β d r) in
/-- `((a,b),c) ↦ ((a,c),b)`. -/
def eqA2 : (α × β) × Cfg d r ≃ (α × Cfg d r) × β := swap23 _ _ _

variable (α β d r) in
/-- `((a,b),c) ↦ ((b,c),a)`. -/
def eqB2 : (α × β) × Cfg d r ≃ (β × Cfg d r) × α :=
  (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)).trans (swap23 _ _ _)

variable (β) in
/-- `M ↦ M ⊗ 1_B` from `Aux ⊗ sites` to `Aux ⊗ B ⊗ sites`. -/
def eA2 : Matrix (α × Cfg d r) (α × Cfg d r) ℂ →ₐ[ℂ]
    Matrix ((α × β) × Cfg d r) ((α × β) × Cfg d r) ℂ :=
  embA (eqA2 α β d r)

variable (α) in
/-- `N ↦ 1_A ⊗ N` from `B ⊗ sites` to `Aux ⊗ B ⊗ sites`. -/
def eB2 : Matrix (β × Cfg d r) (β × Cfg d r) ℂ →ₐ[ℂ]
    Matrix ((α × β) × Cfg d r) ((α × β) × Cfg d r) ℂ :=
  embA (eqB2 α β d r)

lemma eA2_apply (M : Matrix (α × Cfg d r) (α × Cfg d r) ℂ) (a a' : α) (b b' : β) (c c' : Cfg d r) :
    eA2 β M ((a, b), c) ((a', b'), c') = M (a, c) (a', c') * if b = b' then 1 else 0 := by
  rw [eA2, embA_apply]; rfl

lemma eB2_apply (N : Matrix (β × Cfg d r) (β × Cfg d r) ℂ) (a a' : α) (b b' : β) (c c' : Cfg d r) :
    eB2 α N ((a, b), c) ((a', b'), c') = N (b, c) (b', c') * if a = a' then 1 else 0 := by
  rw [eB2, embA_apply]; rfl

lemma eA2_aux (M : Matrix α α ℂ) :
    eA2 β (auxHom α (Cfg d r) M) = auxHom (α × β) (Cfg d r) (auxHom α β M) := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  rw [eA2_apply]
  simp only [auxHom_apply, kronecker_apply, Matrix.one_apply]
  split_ifs <;> ring

lemma eA2_site (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    eA2 β (siteHom α (Cfg d r) Y) = siteHom (α × β) (Cfg d r) Y := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  rw [eA2_apply]
  simp only [siteHom_apply, kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

lemma eB2_aux (N : Matrix β β ℂ) :
    eB2 α (auxHom β (Cfg d r) N) = auxHom (α × β) (Cfg d r) (siteHom α β N) := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  rw [eB2_apply]
  simp only [auxHom_apply, siteHom_apply, kronecker_apply, Matrix.one_apply]
  split_ifs <;> ring

lemma eB2_site (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    eB2 α (siteHom β (Cfg d r) Y) = siteHom (α × β) (Cfg d r) Y := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  rw [eB2_apply]
  simp only [siteHom_apply, kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

lemma eA2_conjTranspose (M : Matrix (α × Cfg d r) (α × Cfg d r) ℂ) : eA2 β Mᴴ = (eA2 β M)ᴴ :=
  (conjTranspose_embA _ _).symm

lemma eB2_conjTranspose (N : Matrix (β × Cfg d r) (β × Cfg d r) ℂ) : eB2 α Nᴴ = (eB2 α N)ᴴ :=
  (conjTranspose_embA _ _).symm

variable (α β d r) in
/-- Matrix units of `Aux` on `(Aux × B) × sites`. -/
def VA2 : MU (Matrix ((α × β) × Cfg d r) ((α × β) × Cfg d r) ℂ) α :=
  ((stdMU α).map (auxHom α (Cfg d r))).map (eA2 β)

variable (α β d r) in
/-- Matrix units of `B` on `(Aux × B) × sites`. -/
def VB2 : MU (Matrix ((α × β) × Cfg d r) ((α × β) × Cfg d r) ℂ) β :=
  ((stdMU β).map (auxHom β (Cfg d r))).map (eB2 α)

lemma VA2_E (a a' : α) : (VA2 α β d r).E a a'
    = auxHom (α × β) (Cfg d r) (auxHom α β (Matrix.single a a' 1)) :=
  eA2_aux _

lemma VB2_E (b b' : β) : (VB2 α β d r).E b b'
    = auxHom (α × β) (Cfg d r) (siteHom α β (Matrix.single b b' 1)) :=
  eB2_aux _

lemma VB2_comm_eA2 (M : Matrix (α × Cfg d r) (α × Cfg d r) ℂ) : (VB2 α β d r).Comm (eA2 β M) := by
  refine kron_induction (α := α) (β := Cfg d r) (eA2 β) (VB2 α β d r).Comm
    (MU.comm_zero _) (fun x y hx hy => MU.comm_add _ hx hy) (fun c x hx => MU.comm_smul _ c hx)
    (fun M Y => ?_) M
  rw [eA2_aux, eA2_site]
  refine MU.comm_mul _ (fun a b => ?_) (fun a b => ?_)
  · rw [VB2_E, ← map_mul, ← map_mul, aux_site_comm]
  · rw [VB2_E]; exact (aux_site_comm _ _).symm

lemma VA2_comm_eB2 (N : Matrix (β × Cfg d r) (β × Cfg d r) ℂ) : (VA2 α β d r).Comm (eB2 α N) := by
  refine kron_induction (α := β) (β := Cfg d r) (eB2 α) (VA2 α β d r).Comm
    (MU.comm_zero _) (fun x y hx hy => MU.comm_add _ hx hy) (fun c x hx => MU.comm_smul _ c hx)
    (fun M Y => ?_) N
  rw [eB2_aux, eB2_site]
  refine MU.comm_mul _ (fun a b => ?_) (fun a b => ?_)
  · rw [VA2_E, ← map_mul, ← map_mul, aux_site_comm]
  · rw [VA2_E]; exact (aux_site_comm _ _).symm

lemma VB2_commutes_VA2 : (VB2 α β d r).Commutes (VA2 α β d r) := by
  intro a b c e
  rw [VB2_E, VA2_E, ← map_mul, ← map_mul, aux_site_comm]

lemma ptr_product2 {A ι κ : Type*} [Ring A] [Algebra ℂ A]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (U : MU A ι) (V : MU A κ) (W : MU A (ι × κ))
    (hE : ∀ a a' b b', W.E (a, b) (a', b') = U.E a a' * V.E b b')
    (hc : ∀ a a' b b', V.E b b' * U.E a a' = U.E a a' * V.E b b') (K : A) :
    U.ptr (V.ptr K) = W.ptr K := by
  simp only [MU.ptr, Fintype.sum_prod_type, hE, Fintype.card_prod, Nat.cast_mul, mul_inv,
    Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a' _ =>
    Finset.sum_congr rfl fun b' _ => ?_
  congr 1
  simp only [mul_assoc]
  rw [hc]

/-- `τ_A ∘ τ_B` is the trace over `Aux ⊗ B`. -/
lemma ptr_VA2_VB2 (K : Matrix ((α × β) × Cfg d r) ((α × β) × Cfg d r) ℂ) :
    (VA2 α β d r).ptr ((VB2 α β d r).ptr K) = siteHom (α × β) (Cfg d r) (ptrA K) := by
  rw [← stdMU_ptr]
  have hE : ∀ a a' b b', ((stdMU (α × β)).map (auxHom (α × β) (Cfg d r))).E (a, b) (a', b')
      = (VA2 α β d r).E a a' * (VB2 α β d r).E b b' := by
    intro a a' b b'
    rw [MU.map_E, stdMU_E, Kpz.Rows.Finite.single_prod, map_mul, VA2_E, VB2_E]
  have hc : ∀ a a' b b', (VB2 α β d r).E b b' * (VA2 α β d r).E a a'
      = (VA2 α β d r).E a a' * (VB2 α β d r).E b b' := fun a a' b b' => VB2_commutes_VA2 b b' a a'
  exact ptr_product2 _ _ _ hE hc K

variable [NeZero d]

lemma chanA2 (G : Gate α d) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    siteHom (α × β) (Cfg d r) (G.TcU Y)
      = (VA2 α β d r).ptr ((eA2 β G.Ug)ᴴ * siteHom (α × β) (Cfg d r) Y * eA2 β G.Ug) := by
  rw [Gate.TcU, ← eA2_site (β := β), ← stdMU_ptr, VA2, ← MU.ptr_map, map_mul, map_mul,
    eA2_conjTranspose, eA2_site]

lemma chanB2 (G : Gate β d) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    siteHom (α × β) (Cfg d r) (G.TcU Y)
      = (VB2 α β d r).ptr ((eB2 α G.Ug)ᴴ * siteHom (α × β) (Cfg d r) Y * eB2 α G.Ug) := by
  rw [Gate.TcU, ← eB2_site (α := α), ← stdMU_ptr, VB2, ← MU.ptr_map, map_mul, map_mul,
    eB2_conjTranspose, eB2_site]

variable [Nonempty α] [Nonempty β]

/-- `𝒯^A_I 𝒯^B_I Y = (τ_A ⊗ τ_B)(𝐔^*(1 ⊗ Y)𝐔)` with `𝐔 = U^B_I U^A_I`. -/
lemma TcU_comp (G1 : Gate α d) (G2 : Gate β d) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    G1.TcU (G2.TcU Y)
      = ptrA ((eB2 α G2.Ug * eA2 β G1.Ug)ᴴ * siteHom (α × β) (Cfg d r) Y
          * (eB2 α G2.Ug * eA2 β G1.Ug)) := by
  apply siteHom_injective (α := α × β)
  have h1 : (VB2 α β d r).Comm (eA2 β G1.Ug) := VB2_comm_eA2 _
  have h2 : (VB2 α β d r).Comm (eA2 β G1.Ug)ᴴ := by rw [← eA2_conjTranspose]; exact VB2_comm_eA2 _
  rw [chanA2, chanB2, ← (VB2 α β d r).ptr_mul_left h2, ← (VB2 α β d r).ptr_mul_right h1,
    ptr_VA2_VB2, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- `𝒯^B_I 𝒯^A_I Y = (τ_A ⊗ τ_B)(𝐔'^*(1 ⊗ Y)𝐔')` with `𝐔' = U^A_I U^B_I`. -/
lemma TcU_comp' (G1 : Gate α d) (G2 : Gate β d) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    G2.TcU (G1.TcU Y)
      = ptrA ((eA2 β G1.Ug * eB2 α G2.Ug)ᴴ * siteHom (α × β) (Cfg d r) Y
          * (eA2 β G1.Ug * eB2 α G2.Ug)) := by
  apply siteHom_injective (α := α × β)
  have h1 : (VA2 α β d r).Comm (eB2 α G2.Ug) := VA2_comm_eB2 _
  have h2 : (VA2 α β d r).Comm (eB2 α G2.Ug)ᴴ := by rw [← eB2_conjTranspose]; exact VA2_comm_eB2 _
  rw [chanB2, chanA2, ← (VA2 α β d r).ptr_mul_left h2, ← (VA2 α β d r).ptr_mul_right h1,
    MU.ptr_comm_ptr _ _ VB2_commutes_VA2, ptr_VA2_VB2, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The finite channels commute when `U^B_I U^A_I = 𝖱 U^A_I U^B_I 𝖱^*` for a unitary `𝖱` acting on
`Aux ⊗ B` only (cyclicity of the auxiliary trace, proof of prop:rows-commute). -/
lemma TcU_comm_of_conj (G1 : Gate α d) (G2 : Gate β d) (U : Matrix (α × β) (α × β) ℂ)
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (hU : eB2 α G2.Ug * eA2 β G1.Ug = auxHom (α × β) (Cfg d r) U * (eA2 β G1.Ug * eB2 α G2.Ug)
      * auxHom (α × β) (Cfg d r) Uᴴ)
    (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    G1.TcU (G2.TcU Y) = G2.TcU (G1.TcU Y) := by
  rw [TcU_comp, TcU_comp']
  have hR1 : (auxHom (α × β) (Cfg d r) U)ᴴ * auxHom (α × β) (Cfg d r) U = 1 := by
    rw [conjTranspose_auxHom, ← map_mul, hU1, map_one]
  set R := auxHom (α × β) (Cfg d r) U with hR
  set S := siteHom (α × β) (Cfg d r) Y with hS
  have hRS : Rᴴ * S * R = S := by
    have hc : Rᴴ * S = S * Rᴴ := by rw [hR, conjTranspose_auxHom]; exact aux_site_comm _ _
    rw [hc, Matrix.mul_assoc, hR1, Matrix.mul_one]
  set W := eA2 β G1.Ug * eB2 α G2.Ug with hW
  have hRh : auxHom (α × β) (Cfg d r) Uᴴ = Rᴴ := by rw [hR, conjTranspose_auxHom]
  rw [hRh] at hU
  have e1 : (R * W * Rᴴ)ᴴ * S * (R * W * Rᴴ) = R * (Wᴴ * (Rᴴ * S * R) * W * Rᴴ) := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [hU, e1, hRS, hR, ptrA_aux_mul, ← hR, Matrix.mul_assoc (Wᴴ * S * W), hR1, Matrix.mul_one]

end Two

/-! ### The train argument -/

section Train

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {d : ℕ}

variable (β d) in
/-- `X ↦ X ⊗ 1_B` on one site: `Aux ⊗ ℂ^d → (Aux × B) ⊗ ℂ^d`. -/
def eA1 : Matrix (α × Fin d) (α × Fin d) ℂ →ₐ[ℂ] Matrix ((α × β) × Fin d) ((α × β) × Fin d) ℂ :=
  embA (swap23 α β (Fin d))

variable (α d) in
/-- `Y ↦ 1_A ⊗ Y` on one site: `B ⊗ ℂ^d → (Aux × B) ⊗ ℂ^d`. -/
def eB1 : Matrix (β × Fin d) (β × Fin d) ℂ →ₐ[ℂ] Matrix ((α × β) × Fin d) ((α × β) × Fin d) ℂ :=
  embA ((Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)).trans (swap23 β α (Fin d)))

lemma eA1_apply (X : Matrix (α × Fin d) (α × Fin d) ℂ) (a a' : α) (b b' : β) (c c' : Fin d) :
    eA1 β d X ((a, b), c) ((a', b'), c') = X (a, c) (a', c') * if b = b' then 1 else 0 := by
  rw [eA1, embA_apply]; rfl

lemma eB1_apply (Y : Matrix (β × Fin d) (β × Fin d) ℂ) (a a' : α) (b b' : β) (c c' : Fin d) :
    eB1 α d Y ((a, b), c) ((a', b'), c') = Y (b, c) (b', c') * if a = a' then 1 else 0 := by
  rw [eB1, embA_apply]; rfl

variable {r : ℕ}

lemma eA2_thA (j : Fin r) (X : Matrix (α × Fin d) (α × Fin d) ℂ) :
    eA2 β (thA j X) = thA (α := α × β) j (eA1 β d X) := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  rw [eA2_apply, thA_apply, thA_apply]
  simp only [thF]
  rw [eA1_apply]
  split_ifs <;> simp

lemma eB2_thA (j : Fin r) (Y : Matrix (β × Fin d) (β × Fin d) ℂ) :
    eB2 α (thA j Y) = thA (α := α × β) j (eB1 α d Y) := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  rw [eB2_apply, thA_apply, thA_apply]
  simp only [thF]
  rw [eB1_apply]
  split_ifs <;> simp

/-- Gates of the two rows at different sites commute. -/
lemma commute_eA2_eB2 {j j' : Fin r} (h : j ≠ j') (X : Matrix (α × Fin d) (α × Fin d) ℂ)
    (Y : Matrix (β × Fin d) (β × Fin d) ℂ) :
    Commute (eA2 β (thA j X)) (eB2 α (thA j' Y)) := by
  have key : ∀ (M : Matrix α α ℂ) (y : Matrix (Fin d) (Fin d) ℂ) (N : Matrix β β ℂ)
      (y' : Matrix (Fin d) (Fin d) ℂ),
      Commute (((eA2 β).comp (thA j)) (auxHom α (Fin d) M) * ((eA2 β).comp (thA j)) (siteHom α (Fin d) y))
        (((eB2 α).comp (thA j')) (auxHom β (Fin d) N)
          * ((eB2 α).comp (thA j')) (siteHom β (Fin d) y')) := by
    intro M y N y'
    simp only [AlgHom.comp_apply, thA_aux, thA_site, eA2_aux, eA2_site, eB2_aux, eB2_site]
    have hAA : Commute (auxHom (α × β) (Cfg d r) (auxHom α β M))
        (auxHom (α × β) (Cfg d r) (siteHom α β N)) := by
      show _ * _ = _ * _
      rw [← map_mul, ← map_mul, aux_site_comm]
    have hAS : Commute (auxHom (α × β) (Cfg d r) (auxHom α β M))
        (siteHom (α × β) (Cfg d r) (loc j' y')) := aux_site_comm _ _
    have hSA : Commute (siteHom (α × β) (Cfg d r) (loc j y))
        (auxHom (α × β) (Cfg d r) (siteHom α β N)) := (aux_site_comm _ _).symm
    have hSS : Commute (siteHom (α × β) (Cfg d r) (loc j y))
        (siteHom (α × β) (Cfg d r) (loc j' y')) := by
      show _ * _ = _ * _
      rw [← map_mul, ← map_mul, loc_comm h]
    exact (hAA.mul_right hAS).mul_left (hSA.mul_right hSS)
  have e1 : eA2 β (thA j X) = ((eA2 β).comp (thA j)) X := rfl
  have e2 : eB2 α (thA j' Y) = ((eB2 α).comp (thA j')) Y := rfl
  rw [e1, e2]
  refine kron_induction (α := α) (β := Fin d) ((eA2 β).comp (thA j))
    (fun z => Commute z (((eB2 α).comp (thA j')) Y)) (Commute.zero_left _)
    (fun x y hx hy => hx.add_left hy) (fun c x hx => hx.smul_left c) (fun M y => ?_) X
  refine kron_induction (α := β) (β := Fin d) ((eB2 α).comp (thA j'))
    (fun z => Commute (((eA2 β).comp (thA j)) (auxHom α (Fin d) M)
      * ((eA2 β).comp (thA j)) (siteHom α (Fin d) y)) z) (Commute.zero_right _)
    (fun x y hx hy => hx.add_right hy) (fun c x hx => hx.smul_right c) (fun N y' => key M y N y') Y

variable [NeZero d] [Nonempty α] [Nonempty β]

/-- **The finite channels commute** (proof of prop:rows-commute) when the one-site gates
satisfy the interchange relation `R_B R_A = 𝖱 (R_A R_B) 𝖱^*` on `(Aux × B) ⊗ ℂ^d`. -/
theorem TcU_comm_of_interchange (G1 : Gate α d) (G2 : Gate β d) (U : Matrix (α × β) (α × β) ℂ)
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (hI : eB1 α d G2.R * eA1 β d G1.R
      = auxHom (α × β) (Fin d) U * (eA1 β d G1.R * eB1 α d G2.R) * auxHom (α × β) (Fin d) Uᴴ)
    (r : ℕ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    G1.TcU (G2.TcU Y) = G2.TcU (G1.TcU Y) := by
  refine TcU_comm_of_conj G1 G2 U hU1 hU2 ?_ Y
  have hR1 : (auxHom (α × β) (Cfg d r) U)ᴴ * auxHom (α × β) (Cfg d r) U = 1 := by
    rw [conjTranspose_auxHom, ← map_mul, hU1, map_one]
  have hR2 : auxHom (α × β) (Cfg d r) U * (auxHom (α × β) (Cfg d r) U)ᴴ = 1 := by
    rw [conjTranspose_auxHom, ← map_mul, hU2, map_one]
  have hnd := lI_nodup r
  set RA := fun j : Fin r => eA2 β (G1.Rg j) with hRA
  set RB := fun j : Fin r => eB2 α (G2.Rg j) with hRB
  have hcomm : ∀ a a' : Fin r, a ≠ a' → Commute (RA a) (RB a') := fun a a' h =>
    commute_eA2_eB2 h G1.R G2.R
  have hsite : ∀ j : Fin r, RB j * RA j = auxHom (α × β) (Cfg d r) U * (RA j * RB j)
      * (auxHom (α × β) (Cfg d r) U)ᴴ := by
    intro j
    simp only [hRA, hRB, Gate.Rg]
    rw [eA2_thA, eB2_thA, ← map_mul, hI, map_mul, map_mul, map_mul, thA_aux, thA_aux,
      conjTranspose_auxHom]
  have hA : eA2 β G1.Ug = ((lI r).map RA).prod := by
    rw [Gate.Ug, map_list_prod, List.map_map]; rfl
  have hB : eB2 α G2.Ug = ((lI r).map RB).prod := by
    rw [Gate.Ug, map_list_prod, List.map_map]; rfl
  rw [hA, hB, ← list_prod_mul_distrib RB RA (lI r) hnd (fun a _ a' _ h => hcomm a a' h),
    List.map_congr_left (fun j _ => hsite j),
    conj_list_prod (auxHom (α × β) (Cfg d r) U) (auxHom (α × β) (Cfg d r) U)ᴴ hR1 hR2,
    list_prod_mul_distrib RA RB (lI r) hnd (fun a _ a' _ h => (hcomm a' a (Ne.symm h)).symm),
    conjTranspose_auxHom]

end Train

/-! ### The rows on `ℋ` -/

section Rows

variable {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β] [DecidableEq β]
  [Nonempty β] {d : ℕ} [NeZero d]

/-- **prop:rows-commute**, `ℋ` part: the rows commute when the finite channels
commute on every `Alg_I`. -/
theorem Trow_comm_of_TcU (G1 : Gate α d) (G2 : Gate β d)
    (h : ∀ (r : ℕ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ), G1.TcU (G2.TcU Y) = G2.TcU (G1.TcU Y)) :
    G1.Trow * G2.Trow = G2.Trow * G1.Trow := by
  refine eq_of_local fun a r Y => ?_
  simp only [ContinuousLinearMap.mul_apply]
  refine ext_coef fun w' => ?_
  set N : ℕ := Kpz.Setting.bd w' + a.natAbs + r + 1
  have hI : Iv a r ⊆ Iv (-(N : ℤ)) (2 * N + 1) := fun y hy => by
    simp only [Iv, Set.mem_setOf_eq] at hy ⊢; push_cast; omega
  have hw' : SuppIn (Iv (-(N : ℤ)) (2 * N + 1)) w' := fun y hy => by
    have := natAbs_le_bd (Finset.mem_coe.1 hy)
    simp only [Iv, Set.mem_setOf_eq]; push_cast; omega
  have hx : emb a r Y ∈ HL (Set.Iic (-(N : ℤ) + ((2 * N + 1 : ℕ) : ℤ) - 1)) :=
    HL_mono ((hI).trans (Iv_subset_Iic _ _)) (emb_mem a Y)
  have e1 : EL (Iv (-(N : ℤ)) (2 * N + 1)) (G1.Trow (G2.Trow (emb a r Y)))
      = emb (-(N : ℤ)) (2 * N + 1) (G1.TcU (G2.TcU (toMat (-(N : ℤ)) (2 * N + 1) (emb a r Y)))) := by
    rw [G1.EL_Trow (G2.Trow_mem_Iic hx), G2.toMat_Trow hx]
  have e2 : EL (Iv (-(N : ℤ)) (2 * N + 1)) (G2.Trow (G1.Trow (emb a r Y)))
      = emb (-(N : ℤ)) (2 * N + 1) (G2.TcU (G1.TcU (toMat (-(N : ℤ)) (2 * N + 1) (emb a r Y)))) := by
    rw [G2.EL_Trow (G1.Trow_mem_Iic hx), G1.toMat_Trow hx]
  rw [h] at e1
  calc (G1.Trow (G2.Trow (emb a r Y)) : Word d → ℂ) w'
      = (EL (Iv (-(N : ℤ)) (2 * N + 1)) (G1.Trow (G2.Trow (emb a r Y))) : Word d → ℂ) w' := by
        rw [EL, cproj_apply_pos _ hw']
    _ = (EL (Iv (-(N : ℤ)) (2 * N + 1)) (G2.Trow (G1.Trow (emb a r Y))) : Word d → ℂ) w' := by
        rw [e1, e2]
    _ = _ := by rw [EL, cproj_apply_pos _ hw']

/-- The fibre form of prop:rows-commute (field `T_comm`): if the second row and its adjoint are
fibred at `k`, the fibre rows commute. -/
theorem Tf_comm_of_fibred (G1 : Gate α d) (G2 : Gate β d)
    (hc : G1.Trow * G2.Trow = G2.Trow * G1.Trow) {k : ℝ} (hF : Fibred k G2.Trow)
    (hF' : Fibred k (ContinuousLinearMap.adjoint G2.Trow)) :
    G1.Tf k * G2.Tf k = G2.Tf k * G1.Tf k :=
  fibOp_comm hF hF' hc

end Rows

/-! ### Lax families -/

section Lax

open Kpz.LaxFamily

variable {N n : ℕ} {S : Setting N n} {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]

/-- `(Aux × B) ⊗ ℂ^d ≃ Aux ⊗ B ⊗ ℂ^d`, as an algebra isomorphism of the matrix algebras. -/
def rho3 (α β : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (d : ℕ) :
    Matrix (α × β × Fin d) (α × β × Fin d) ℂ ≃ₐ[ℂ] Matrix ((α × β) × Fin d) ((α × β) × Fin d) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodAssoc α β (Fin d)).symm

section Rho

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {d : ℕ}

lemma rho3_apply (M : Matrix (α × β × Fin d) (α × β × Fin d) ℂ) (a a' : α) (b b' : β)
    (c c' : Fin d) : rho3 α β d M ((a, b), c) ((a', b'), c') = M (a, b, c) (a', b', c') := by
  simp [rho3, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply]

lemma rho3_emb13 (X : Matrix (α × Fin d) (α × Fin d) ℂ) :
    rho3 α β d (emb13 X) = eA1 β d X := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  rw [rho3_apply, eA1_apply, emb13_apply]

lemma rho3_emb23 (Y : Matrix (β × Fin d) (β × Fin d) ℂ) :
    rho3 α β d (emb23 Y) = eB1 α d Y := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  rw [rho3_apply, eB1_apply, emb23_apply, mul_comm]

lemma rho3_emb12 (U : Matrix (α × β) (α × β) ℂ) :
    rho3 α β d (emb12 U) = auxHom (α × β) (Fin d) U := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  rw [rho3_apply, emb12_apply, auxHom_apply, kronecker_apply, Matrix.one_apply]

end Rho

/-- `R_s(0) = (i/√W_s) Z_s`. -/
lemma lax_R_zero (F : LaxData S ι) (s : ℕ) :
    F.R s 0 = (((Real.sqrt (F.W s))⁻¹ : ℂ) * Complex.I) • F.Z s := by
  unfold LaxData.R LaxData.L
  rw [show ((0 : ℝ) ^ 2 + F.W s) = F.W s by ring, Complex.ofReal_zero, zero_smul, zero_add,
    smul_smul]

/-- **The one-site interchange relation for a Lax family** (R3) at `u = 0` (proof of
thm:lax-family): `R_t(0)_{B} R_s(0)_{A} = 𝖱 (R_s(0)_A R_t(0)_B) 𝖱^*`. -/
theorem lax_interchange (F : LaxData S ι) (hF1 : F.R1) (hF3 : F.R3) {s t : ℕ} (hs : 1 ≤ s)
    (ht : 1 ≤ t) :
    ∃ U : Matrix (ι s × ι t) (ι s × ι t) ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      eB1 (ι s) n (laxGate F hF1 t ht 0).R * eA1 (ι t) n (laxGate F hF1 s hs 0).R
        = auxHom (ι s × ι t) (Fin n) U
          * (eA1 (ι t) n (laxGate F hF1 s hs 0).R * eB1 (ι s) n (laxGate F hF1 t ht 0).R)
          * auxHom (ι s × ι t) (Fin n) Uᴴ := by
  obtain ⟨U, hU, hI⟩ := hF3 s t hs ht
  refine ⟨U, mul_eq_one_comm.1 hU, hU, ?_⟩
  have h := congrArg (rho3 (ι s) (ι t) n) hI
  simp only [map_mul, rho3_emb12, rho3_emb13, rho3_emb23] at h
  rw [laxGate_R, laxGate_R, lax_R_zero, lax_R_zero, map_smul, map_smul, smul_mul_smul_comm,
    smul_mul_smul_comm, mul_smul_comm, smul_mul_assoc, ← h, mul_comm (((Real.sqrt (F.W s))⁻¹ : ℂ)
      * Complex.I)]

/-- **prop:rows-commute for a Lax family** (with (R3), proof of thm:lax-family): the zero-rapidity rows
commute on `ℋ`, `T_s T_t = T_t T_s`. -/
theorem lax_Trow_comm [NeZero n] (F : LaxData S ι) (hF1 : F.R1) (hF3 : F.R3) {s t : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) [Nonempty (ι s)] [Nonempty (ι t)] :
    (laxGate F hF1 s hs 0).Trow * (laxGate F hF1 t ht 0).Trow
      = (laxGate F hF1 t ht 0).Trow * (laxGate F hF1 s hs 0).Trow := by
  obtain ⟨U, hU1, hU2, hI⟩ := lax_interchange F hF1 hF3 hs ht
  exact Trow_comm_of_TcU _ _ fun r Y => TcU_comm_of_interchange _ _ U hU1 hU2 hI r Y

end Lax

end Kpz.Rows
