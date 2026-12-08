import Kpz.Inputs.Pieri
import Kpz.Rows.Finite.Powers

/-!
# `Kpz.Rows.Finite`: commutation of finite-volume rows (lem:interchange, prop:rows-commute)

* `PieriRule d s t` — the two consequences of Pieri's rule (ext:pieri) used in
  lem:interchange, stated on the concrete `Sym^s ℂ^d ⊗ Sym^t ℂ^d` (`SAB d s t`) and
  `Sym^s ⊗ Sym^t ⊗ ℂ^d`:
  `hP1`: `Π_{j ≤ min(s,t)} (C_tot - C_{(s+t-j,j)}) = 0`;
  `hP2`: `Π_ν (C'_tot - C_ν) · (Π_{k ≠ l} (C_tot - C_{(s+t-k,k)}) ⊗ 1) = 0`, `ν` running over
  the shapes obtained from `(s+t-l, l)` by adding one box.
* The two-auxiliary model `T3 = (Sym^s × Sym^t) × Cfg d r` with generators `LA3`, `LB3` and
  sites `U3 j`; `PieriPair` holds at every site (`pieriPair3`), so eq:RLL holds there (`rll3`) with the
  same unitary `Rd3 δ = 1 ⊗ 𝖱(δ)` at every site.
* General-rapidity gates `Rsu s r u j = R_j(u)` on `Aux_s ⊗ (ℂ^d)^{⊗r}`, gate products `UGu` and
  channels `Tu s u G Y = τ_A(U_G(u)^*(1 ⊗ Y)U_G(u))`; `Tu s 0 G = Tc G`.
* `Tu_comp`: `𝒯^{(s,u)}𝒯^{(t,v)} Y = (τ_A ⊗ τ_B)(𝐔^*(1⊗Y)𝐔)` with `𝐔 = U_B(v) U_A(u)`.
* `rows_commute`: `𝒯^{(s,u)}_G ∘ 𝒯^{(t,v)}_G = 𝒯^{(t,v)}_G ∘ 𝒯^{(s,u)}_G` (finite volume).
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix Finset Polynomial
open scoped Kronecker

namespace Kpz.Rows.Finite

open Kpz.CurrentBound Kpz.Inputs

open Kpz.Lax

/-! ### Site embedding for an arbitrary auxiliary space -/

section SiteEmb

variable {α : Type*} [Fintype α] [DecidableEq α] {d r : ℕ}

/-- `α × Cfg d r ≃ (α × Fin d) × (the other sites)`, splitting off site `j`. -/
def eSg (α : Type*) (j : Fin r) : α × Cfg d r ≃ (α × Fin d) × ({i // i ≠ j} → Fin d) :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.piSplitAt j (fun _ => Fin d))).trans
    (Equiv.prodAssoc _ _ _).symm

lemma eSg_apply (j : Fin r) (ρ : α) (c : Cfg d r) :
    eSg α j (ρ, c) = ((ρ, c j), fun i : {i // i ≠ j} => c i) := rfl

/-- Operators on `α ⊗ ℂ^d` placed at site `j`. -/
def sEmbG (j : Fin r) : Matrix (α × Fin d) (α × Fin d) ℂ →ₐ[ℂ] Matrix (α × Cfg d r) (α × Cfg d r) ℂ :=
  embA (eSg α j)

lemma sEmbG_apply (j : Fin r) (Z : Matrix (α × Fin d) (α × Fin d) ℂ) (ρ ρ' : α) (c c' : Cfg d r) :
    sEmbG j Z (ρ, c) (ρ', c')
      = if c' = Function.update c j (c' j) then Z (ρ, c j) (ρ', c' j) else 0 := by
  rw [sEmbG, embA_apply, eSg_apply, eSg_apply]
  by_cases h : c' = Function.update c j (c' j)
  · rw [if_pos ((rest_eq_iff j c c').2 h), if_pos h, mul_one]
  · rw [if_neg (fun h' => h ((rest_eq_iff j c c').1 h')), if_neg h, mul_zero]

lemma sEmbG_aux (j : Fin r) (M : Matrix α α ℂ) :
    sEmbG j (auxHom α (Fin d) M) = auxHom α (Cfg d r) M := by
  ext ⟨ρ, c⟩ ⟨ρ', c'⟩
  rw [sEmbG_apply]
  simp only [auxHom_apply, kronecker_apply, Matrix.one_apply]
  by_cases h : c = c'
  · subst h; simp
  · rw [if_neg h, mul_zero]
    have := (eq_iff_update c c' j).not.mp h
    by_cases h1 : c' = Function.update c j (c' j)
    · rw [if_pos h1, if_neg (fun h2 => this ⟨h1, h2⟩), mul_zero]
    · rw [if_neg h1]

lemma sEmbG_site (j : Fin r) (o : Matrix (Fin d) (Fin d) ℂ) :
    sEmbG j (siteHom α (Fin d) o) = siteHom α (Cfg d r) (loc j o) := by
  ext ⟨ρ, c⟩ ⟨ρ', c'⟩
  rw [sEmbG_apply]
  simp only [siteHom_apply, kronecker_apply, Matrix.one_apply, loc_apply]
  split_ifs <;> simp

end SiteEmb

/-! ### The two-auxiliary model -/

section Three

variable {d s t : ℕ} (r : ℕ)

/-- `(Sym^s ⊗ Sym^t) ⊗ (ℂ^d)^{⊗r}`. -/
abbrev T3 (d s t r : ℕ) := SAB d s t × Cfg d r

/-- Generators of `Aux = Sym^s` on `T3`. -/
def LA3 : GlRel (Matrix (T3 d s t r) (T3 d s t r) ℂ) d s :=
  ((symRep d s).map (auxHom (SymIdx d s) (SymIdx d t))).map (auxHom (SAB d s t) (Cfg d r))

/-- Generators of `B = Sym^t` on `T3`. -/
def LB3 : GlRel (Matrix (T3 d s t r) (T3 d s t r) ℂ) d t :=
  ((symRep d t).map (siteHom (SymIdx d s) (SymIdx d t))).map (auxHom (SAB d s t) (Cfg d r))

/-- Units of site `j` on `T3`. -/
def U3 (j : Fin r) : MU (Matrix (T3 d s t r) (T3 d s t r) ℂ) (Fin d) :=
  (siteMU j).map (siteHom (SAB d s t) (Cfg d r))

variable {r}

lemma LA3_g (a b : Fin d) : (LA3 (s := s) (t := t) r).g a b
    = auxHom (SAB d s t) (Cfg d r) (auxHom (SymIdx d s) (SymIdx d t) ((symRep d s).g a b)) := rfl

lemma LB3_g (a b : Fin d) : (LB3 (s := s) (t := t) r).g a b
    = auxHom (SAB d s t) (Cfg d r) (siteHom (SymIdx d s) (SymIdx d t) ((symRep d t).g a b)) := rfl

lemma U3_E (j : Fin r) (a b : Fin d) : (U3 (s := s) (t := t) r j).E a b
    = siteHom (SAB d s t) (Cfg d r) (loc j (eu a b)) := rfl

lemma cAB3 (a b c e : Fin d) : Commute ((LA3 (s := s) (t := t) r).g a b) ((LB3 r).g c e) := by
  show _ * _ = _ * _
  rw [LA3_g, LB3_g, ← map_mul, ← map_mul, aux_site_comm]

lemma icPair3 (j : Fin r) : IcPair (LA3 (d := d) (s := s) (t := t) r) (LB3 r) (U3 r j) where
  cA a b c e := by rw [LA3_g, U3_E]; exact aux_site_comm _ _
  cB a b c e := by rw [LB3_g, U3_E]; exact aux_site_comm _ _
  cAB := fun a b c e => cAB3 a b c e

lemma cas3 : icCas ((LA3 (s := s) (t := t) r).g + (LB3 r).g)
    = auxHom (SAB d s t) (Cfg d r) (CtotM d s t) := by
  rw [CtotM, icCas_map]
  congr 1
  funext a b
  simp only [Pi.add_apply, LA3_g, LB3_g, gTot, map_add]

lemma cas3S (j : Fin r) : icCas ((LA3 (s := s) (t := t) r).g + (LB3 r).g + (U3 r j).E)
    = sEmbG j (CtotS d s t) := by
  rw [CtotS, icCas_map]
  congr 1
  funext a b
  simp only [Pi.add_apply, LA3_g, LB3_g, U3_E, gTot, map_add, sEmbG_aux, sEmbG_site]
  rfl

/-- The hypotheses of lem:interchange hold at every site of `T3`. -/
lemma pieriPair3 [NeZero d] (j : Fin r) :
    PieriPair (LA3 (d := d) (s := s) (t := t) r) (LB3 r) (U3 r j) :=
  { icPair3 j with
    hP1 := by rw [cas3, aeval_algHom_apply, (Kpz.Inputs.pieri NeZero.one_le s t).hP1, map_zero]
    hP2 := fun l hl => by
      rw [cas3S, cas3, aeval_algHom_apply, aeval_algHom_apply,
        ← sEmbG_aux (r := r) j, ← map_mul, (Kpz.Inputs.pieri NeZero.one_le s t).hP2 l hl, map_zero] }

/-- `Rd3 δ = 1 ⊗ 𝖱(δ)` on `T3`. -/
def Rd3 (d s t r : ℕ) (δ : ℝ) : Matrix (T3 d s t r) (T3 d s t r) ℂ :=
  RdI (icS s t) (omC s t) (icOm (LA3 (s := s) (t := t) r).g (LB3 r).g) (s + t) δ

lemma RdI_map {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] (f : A →ₐ[ℂ] B)
    (S : Finset ℕ) (ω : ℕ → ℂ) (x : A) (n : ℕ) (δ : ℝ) :
    f (RdI S ω x n δ) = RdI S ω (f x) n δ := by
  simp only [RdI, spP, map_sum, map_smul, aeval_algHom_apply]

lemma Rd3_eq (δ : ℝ) : Rd3 d s t r δ = auxHom (SAB d s t) (Cfg d r)
    (RdI (icS s t) (omC s t) (icOm ((symRep d s).map (auxHom (SymIdx d s) (SymIdx d t))).g
      ((symRep d t).map (siteHom (SymIdx d s) (SymIdx d t))).g) (s + t) δ) := by
  rw [RdI_map, icOm_map]; rfl

lemma starG3A : StarG (LA3 (d := d) (s := s) (t := t) r) := fun a b => by
  rw [LA3_g, LA3_g, star_auxHom, conjTranspose_auxHom, symRep_star]

lemma starG3B : StarG (LB3 (d := d) (s := s) (t := t) r) := fun a b => by
  rw [LB3_g, LB3_g, star_auxHom, conjTranspose_siteHom, symRep_star]

lemma spec3 [NeZero d] :
    Spec (icS s t) (omC s t) (icOm (LA3 (d := d) (s := s) (t := t) r).g (LB3 r).g) :=
  spec_of (fun a b c e => cAB3 a b c e) (by rw [cas3, aeval_algHom_apply, (Kpz.Inputs.pieri NeZero.one_le s t).hP1, map_zero])

lemma Rd3_unitary [NeZero d] (δ : ℝ) :
    (Rd3 d s t r δ)ᴴ * Rd3 d s t r δ = 1 ∧ Rd3 d s t r δ * (Rd3 d s t r δ)ᴴ = 1 := by
  have h := RdI_unitary_gen (fun a b c e => cAB3 (r := r) a b c e) (spec3 (d := d) (s := s) (t := t) (r := r))
    (starG3A (r := r)) (starG3B (r := r)) δ
  simpa [star_eq_conjTranspose, Rd3] using h

/-- eq:RLL at site `j` of `T3`: `R_B(v) R_A(u) = 𝖱 R_A(u) R_B(v) 𝖱^*`, `δ = (u-v)/2`. -/
lemma rll3 [NeZero d] (j : Fin r) (u v : ℝ) :
    Rop (LB3 (s := s) (t := t) r) (U3 r j) v * Rop (LA3 r) (U3 r j) u
      = Rd3 d s t r ((u - v) / 2) * (Rop (LA3 r) (U3 r j) u * Rop (LB3 r) (U3 r j) v)
        * (Rd3 d s t r ((u - v) / 2))ᴴ := by
  have h := (pieriPair3 (d := d) (s := s) (t := t) j).rll_R u v ((u - v) / 2) (by ring)
  rw [Rd3, h, Matrix.mul_assoc, ← Rd3, (Rd3_unitary _).2, Matrix.mul_one]

end Three

/-! ### Partial traces -/

section Ptr

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Cyclicity of the auxiliary trace for operators acting on the auxiliary factor only. -/
lemma ptrA_aux_mul (M : Matrix α α ℂ) (K : Matrix (α × β) (α × β) ℂ) :
    ptrA (auxHom α β M * K) = ptrA (K * auxHom α β M) := by
  ext c c'
  simp only [ptrA, Matrix.mul_apply, auxHom_apply, kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type,
    mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a1 _ => by ring

lemma conj_list_prod {M ι : Type*} [Monoid M] (R Ri : M) (hR : Ri * R = 1) (hR' : R * Ri = 1)
    (L : List ι) (g : ι → M) :
    (L.map (fun j => R * g j * Ri)).prod = R * (L.map g).prod * Ri := by
  induction L with
  | nil => simp [hR']
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons]
    simp only [mul_assoc]
    rw [← mul_assoc Ri R, hR, one_mul]

end Ptr

/-! ### General-rapidity channels and their commutation -/

section Chan

variable {d : ℕ} [NeZero d] {r : ℕ}

/-- The gate `R_j(u) = (u + iZ_j)/√W(u)` on `Aux_s ⊗ (ℂ^d)^{⊗r}` (eq:R). -/
def Rsu (s : ℕ) (u : ℝ) (j : Fin r) : Matrix (Big d s r) (Big d s r) ℂ :=
  Rop (Lc d s r) ((Fc d s r).U j) u

/-- `U_G(u) = Π_{j ∈ G} R_j(u)` (larger sites to the left, as `UG`). -/
def UGu (s : ℕ) (u : ℝ) (G : Finset (Fin r)) : Matrix (Big d s r) (Big d s r) ℂ :=
  (((lI r).filter (· ∈ G)).map (Rsu (d := d) s u)).prod

/-- The channel `𝒯^{(s,u)}_G Y = τ_A(U_G(u)^*(1 ⊗ Y)U_G(u))` (eq:finite-channel at rapidity
`u`). -/
def Tu (s : ℕ) (u : ℝ) (G : Finset (Fin r)) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    Matrix (Cfg d r) (Cfg d r) ℂ :=
  ptrA ((UGu s u G)ᴴ * siteHom (SymIdx d s) (Cfg d r) Y * UGu s u G)

/-- At zero rapidity `Tu` is the channel `Tc` of `Kpz.Lax`. -/
lemma Tu_zero (s : ℕ) (G : Finset (Fin r)) : Tu (d := d) s 0 G = Tc (s := s) G := rfl

end Chan

section Two

variable {d s t r : ℕ} [NeZero d]

variable (d s t r) in
/-- `((a,b),c) ↦ ((a,c),b)`. -/
def eqA : T3 d s t r ≃ (SymIdx d s × Cfg d r) × SymIdx d t := swap23 _ _ _

variable (d s t r) in
/-- `((a,b),c) ↦ ((b,c),a)`. -/
def eqB : T3 d s t r ≃ (SymIdx d t × Cfg d r) × SymIdx d s :=
  (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)).trans (swap23 _ _ _)

variable (t) in
/-- `M ↦ M ⊗ 1_B` from `Aux ⊗ sites` to `Aux ⊗ B ⊗ sites`. -/
def eA : Matrix (Big d s r) (Big d s r) ℂ →ₐ[ℂ] Matrix (T3 d s t r) (T3 d s t r) ℂ :=
  embA (eqA d s t r)

variable (s) in
/-- `N ↦ 1_A ⊗ N` from `B ⊗ sites` to `Aux ⊗ B ⊗ sites`. -/
def eB : Matrix (Big d t r) (Big d t r) ℂ →ₐ[ℂ] Matrix (T3 d s t r) (T3 d s t r) ℂ :=
  embA (eqB d s t r)

lemma eA_apply (M : Matrix (Big d s r) (Big d s r) ℂ) (a a' : SymIdx d s) (b b' : SymIdx d t)
    (c c' : Cfg d r) :
    eA t M ((a, b), c) ((a', b'), c') = M (a, c) (a', c') * if b = b' then 1 else 0 := by
  rw [eA, embA_apply]; rfl

lemma eB_apply (N : Matrix (Big d t r) (Big d t r) ℂ) (a a' : SymIdx d s) (b b' : SymIdx d t)
    (c c' : Cfg d r) :
    eB s N ((a, b), c) ((a', b'), c') = N (b, c) (b', c') * if a = a' then 1 else 0 := by
  rw [eB, embA_apply]; rfl

lemma eA_aux (M : Matrix (SymIdx d s) (SymIdx d s) ℂ) :
    eA t (auxHom (SymIdx d s) (Cfg d r) M)
      = auxHom (SAB d s t) (Cfg d r) (auxHom (SymIdx d s) (SymIdx d t) M) := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  rw [eA_apply]
  simp only [auxHom_apply, kronecker_apply, Matrix.one_apply]
  split_ifs <;> ring

lemma eA_site (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    eA t (siteHom (SymIdx d s) (Cfg d r) Y) = siteHom (SAB d s t) (Cfg d r) Y := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  rw [eA_apply]
  simp only [siteHom_apply, kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

lemma eB_aux (N : Matrix (SymIdx d t) (SymIdx d t) ℂ) :
    eB s (auxHom (SymIdx d t) (Cfg d r) N)
      = auxHom (SAB d s t) (Cfg d r) (siteHom (SymIdx d s) (SymIdx d t) N) := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  rw [eB_apply]
  simp only [auxHom_apply, siteHom_apply, kronecker_apply, Matrix.one_apply]
  split_ifs <;> ring

lemma eB_site (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    eB s (siteHom (SymIdx d t) (Cfg d r) Y) = siteHom (SAB d s t) (Cfg d r) Y := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  rw [eB_apply]
  simp only [siteHom_apply, kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

lemma eA_conjTranspose (M : Matrix (Big d s r) (Big d s r) ℂ) : eA t Mᴴ = (eA t M)ᴴ :=
  (conjTranspose_embA _ _).symm

lemma eB_conjTranspose (N : Matrix (Big d t r) (Big d t r) ℂ) : eB s Nᴴ = (eB s N)ᴴ :=
  (conjTranspose_embA _ _).symm

lemma eA_R (u : ℝ) (j : Fin r) : eA t (Rsu s u j) = Rop (LA3 (d := d) (s := s) (t := t) r) (U3 r j) u := by
  rw [Rsu, ← Rop_map]
  exact Rop_congr (fun a b => eA_aux _) (fun a b => eA_site _) u

lemma eB_R (v : ℝ) (j : Fin r) : eB s (Rsu t v j) = Rop (LB3 (d := d) (s := s) (t := t) r) (U3 r j) v := by
  rw [Rsu, ← Rop_map]
  exact Rop_congr (fun a b => eB_aux _) (fun a b => eB_site _) v

lemma eA_UGu (u : ℝ) (G : Finset (Fin r)) : eA t (UGu s u G)
    = (((lI r).filter (· ∈ G)).map (fun j => Rop (LA3 (d := d) (s := s) (t := t) r) (U3 r j) u)).prod := by
  rw [UGu, map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left (fun j _ => eA_R u j)

lemma eB_UGu (v : ℝ) (G : Finset (Fin r)) : eB s (UGu t v G)
    = (((lI r).filter (· ∈ G)).map (fun j => Rop (LB3 (d := d) (s := s) (t := t) r) (U3 r j) v)).prod := by
  rw [UGu, map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left (fun j _ => eB_R v j)

variable (d s t r) in
/-- Matrix units of `Aux` on `T3`. -/
def VA : MU (Matrix (T3 d s t r) (T3 d s t r) ℂ) (SymIdx d s) :=
  ((stdMU (SymIdx d s)).map (auxHom (SymIdx d s) (Cfg d r))).map (eA t)

variable (d s t r) in
/-- Matrix units of `B` on `T3`. -/
def VB : MU (Matrix (T3 d s t r) (T3 d s t r) ℂ) (SymIdx d t) :=
  ((stdMU (SymIdx d t)).map (auxHom (SymIdx d t) (Cfg d r))).map (eB s)

lemma VA_E (a a' : SymIdx d s) : (VA d s t r).E a a'
    = auxHom (SAB d s t) (Cfg d r) (auxHom (SymIdx d s) (SymIdx d t) (Matrix.single a a' 1)) :=
  eA_aux _

lemma VB_E (b b' : SymIdx d t) : (VB d s t r).E b b'
    = auxHom (SAB d s t) (Cfg d r) (siteHom (SymIdx d s) (SymIdx d t) (Matrix.single b b' 1)) :=
  eB_aux _

lemma chanA (u : ℝ) (G : Finset (Fin r)) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    siteHom (SAB d s t) (Cfg d r) (Tu s u G Y)
      = (VA d s t r).ptr ((eA t (UGu s u G))ᴴ * siteHom (SAB d s t) (Cfg d r) Y * eA t (UGu s u G)) := by
  rw [Tu, ← eA_site (t := t), ← stdMU_ptr, VA, ← MU.ptr_map, map_mul, map_mul, eA_conjTranspose,
    eA_site]

lemma chanB (v : ℝ) (G : Finset (Fin r)) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    siteHom (SAB d s t) (Cfg d r) (Tu t v G Y)
      = (VB d s t r).ptr ((eB s (UGu t v G))ᴴ * siteHom (SAB d s t) (Cfg d r) Y * eB s (UGu t v G)) := by
  rw [Tu, ← eB_site (s := s), ← stdMU_ptr, VB, ← MU.ptr_map, map_mul, map_mul, eB_conjTranspose,
    eB_site]

lemma VB_comm_eA (M : Matrix (Big d s r) (Big d s r) ℂ) : (VB d s t r).Comm (eA t M) := by
  refine kron_induction (α := SymIdx d s) (β := Cfg d r) (eA t) (VB d s t r).Comm
    (MU.comm_zero _) (fun x y hx hy => MU.comm_add _ hx hy) (fun c x hx => MU.comm_smul _ c hx)
    (fun M Y => ?_) M
  rw [eA_aux, eA_site]
  refine MU.comm_mul _ (fun a b => ?_) (fun a b => ?_)
  · rw [VB_E, ← map_mul, ← map_mul, aux_site_comm]
  · rw [VB_E]; exact (aux_site_comm _ _).symm

lemma VA_comm_eB (N : Matrix (Big d t r) (Big d t r) ℂ) : (VA d s t r).Comm (eB s N) := by
  refine kron_induction (α := SymIdx d t) (β := Cfg d r) (eB s) (VA d s t r).Comm
    (MU.comm_zero _) (fun x y hx hy => MU.comm_add _ hx hy) (fun c x hx => MU.comm_smul _ c hx)
    (fun M Y => ?_) N
  rw [eB_aux, eB_site]
  refine MU.comm_mul _ (fun a b => ?_) (fun a b => ?_)
  · rw [VA_E, ← map_mul, ← map_mul, aux_site_comm]
  · rw [VA_E]; exact (aux_site_comm _ _).symm

lemma VB_commutes_VA : (VB d s t r).Commutes (VA d s t r) := by
  intro a b c e
  rw [VB_E, VA_E, ← map_mul, ← map_mul, aux_site_comm]

private lemma ptr_product {A ι κ : Type*} [Ring A] [Algebra ℂ A]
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
lemma ptr_VA_VB (K : Matrix (T3 d s t r) (T3 d s t r) ℂ) :
    (VA d s t r).ptr ((VB d s t r).ptr K) = siteHom (SAB d s t) (Cfg d r) (ptrA K) := by
  rw [← stdMU_ptr]
  have hE : ∀ a a' b b', ((stdMU (SAB d s t)).map (auxHom (SAB d s t) (Cfg d r))).E (a, b) (a', b')
      = (VA d s t r).E a a' * (VB d s t r).E b b' := by
    intro a a' b b'
    rw [MU.map_E, stdMU_E, single_prod, map_mul, VA_E, VB_E]
  have hc : ∀ a a' b b', (VB d s t r).E b b' * (VA d s t r).E a a'
      = (VA d s t r).E a a' * (VB d s t r).E b b' := fun a a' b b' => VB_commutes_VA b b' a a'
  exact ptr_product _ _ _ hE hc K

/-- `𝒯^{(s,u)}_G 𝒯^{(t,v)}_G Y = (τ_A ⊗ τ_B)(𝐔^*(1 ⊗ Y)𝐔)` with `𝐔 = U_B(v) U_A(u)`. -/
lemma Tu_comp (u v : ℝ) (G : Finset (Fin r)) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    Tu s u G (Tu t v G Y)
      = ptrA ((eB s (UGu t v G) * eA t (UGu s u G))ᴴ * siteHom (SAB d s t) (Cfg d r) Y
          * (eB s (UGu t v G) * eA t (UGu s u G))) := by
  apply siteHom_injective (α := SAB d s t)
  have h1 : (VB d s t r).Comm (eA t (UGu s u G)) := VB_comm_eA _
  have h2 : (VB d s t r).Comm (eA t (UGu s u G))ᴴ := by rw [← eA_conjTranspose]; exact VB_comm_eA _
  rw [chanA, chanB, ← (VB d s t r).ptr_mul_left h2, ← (VB d s t r).ptr_mul_right h1, ptr_VA_VB,
    conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- `𝒯^{(t,v)}_G 𝒯^{(s,u)}_G Y = (τ_A ⊗ τ_B)(𝐔'^*(1 ⊗ Y)𝐔')` with `𝐔' = U_A(u) U_B(v)`. -/
lemma Tu_comp' (u v : ℝ) (G : Finset (Fin r)) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    Tu t v G (Tu s u G Y)
      = ptrA ((eA t (UGu s u G) * eB s (UGu t v G))ᴴ * siteHom (SAB d s t) (Cfg d r) Y
          * (eA t (UGu s u G) * eB s (UGu t v G))) := by
  apply siteHom_injective (α := SAB d s t)
  have h1 : (VA d s t r).Comm (eB s (UGu t v G)) := VA_comm_eB _
  have h2 : (VA d s t r).Comm (eB s (UGu t v G))ᴴ := by rw [← eB_conjTranspose]; exact VA_comm_eB _
  rw [chanB, chanA, ← (VA d s t r).ptr_mul_left h2, ← (VA d s t r).ptr_mul_right h1,
    MU.ptr_comm_ptr _ _ VB_commutes_VA, ptr_VA_VB, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Gates of the two rows at different sites commute. -/
lemma comm_RA_RB {a a' : Fin r} (h : a ≠ a') (u v : ℝ) :
    Commute (Rop (LA3 (d := d) (s := s) (t := t) r) (U3 r a) u) (Rop (LB3 r) (U3 r a') v) := by
  refine comm_Rop (fun c e => ?_) (fun c e => ?_) v
  · exact (comm_Rop (fun x y => (cAB3 x y c e).symm)
      (fun x y => ((icPair3 a).cB c e x y : Commute _ _)) u).symm
  · refine (comm_Rop (fun x y => ((icPair3 a').cA x y c e : Commute _ _).symm)
      (fun x y => ?_) u).symm
    show _ * _ = _ * _
    rw [U3_E, U3_E, ← map_mul, ← map_mul, loc_comm (Ne.symm h)]

/-- **prop:rows-commute** (finite volume): `𝒯^{(s,u)}_G ∘ 𝒯^{(t,v)}_G = 𝒯^{(t,v)}_G ∘ 𝒯^{(s,u)}_G`,
given Pieri's rule for `Sym^s ⊗ Sym^t`. -/
theorem rows_commute (u v : ℝ) (G : Finset (Fin r))
    (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    Tu s u G (Tu t v G Y) = Tu t v G (Tu s u G Y) := by
  rw [Tu_comp, Tu_comp']
  set L := (lI r).filter (· ∈ G) with hL
  have hnd : L.Nodup := (lI_nodup r).filter _
  obtain ⟨hR1, hR2⟩ := Rd3_unitary (d := d) (s := s) (t := t) (r := r) ((u - v) / 2)
  have hRa := Rd3_eq (r := r) (d := d) (s := s) (t := t) ((u - v) / 2)
  set R := Rd3 d s t r ((u - v) / 2) with hR
  set RA := fun j => Rop (LA3 (d := d) (s := s) (t := t) r) (U3 r j) u
  set RB := fun j => Rop (LB3 (d := d) (s := s) (t := t) r) (U3 r j) v
  set S := siteHom (SAB d s t) (Cfg d r) Y with hS
  have hU : eB s (UGu t v G) * eA t (UGu s u G) = R * (eA t (UGu s u G) * eB s (UGu t v G)) * Rᴴ := by
    rw [eA_UGu, eB_UGu, ← list_prod_mul_distrib RB RA L hnd
      (fun a _ a' _ h => comm_RA_RB h u v)]
    rw [List.map_congr_left (fun j _ => rll3 j u v), ← hR, conj_list_prod R Rᴴ hR1 hR2,
      list_prod_mul_distrib RA RB L hnd (fun a _ a' _ h => (comm_RA_RB (Ne.symm h) u v).symm)]
  have hRS : Rᴴ * S * R = S := by
    have hc : Rᴴ * S = S * Rᴴ := by rw [hRa, conjTranspose_auxHom]; exact aux_site_comm _ _
    rw [hc, Matrix.mul_assoc, hR1, Matrix.mul_one]
  set W : Matrix (T3 d s t r) (T3 d s t r) ℂ := eA t (UGu s u G) * eB s (UGu t v G) with hW
  have e1 : (R * W * Rᴴ)ᴴ * S * (R * W * Rᴴ) = R * (Wᴴ * (Rᴴ * S * R) * W * Rᴴ) := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [hU, e1, hRS, hRa, ptrA_aux_mul, ← hRa, Matrix.mul_assoc (Wᴴ * S * W), hR1, Matrix.mul_one]

/-- prop:rows-commute at zero rapidity: `𝒯^{(s)}_G ∘ 𝒯^{(t)}_G = 𝒯^{(t)}_G ∘ 𝒯^{(s)}_G`. -/
theorem rows_commute_zero (G : Finset (Fin r))
    (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    Tc (s := s) G (Tc (s := t) G Y) = Tc (s := t) G (Tc (s := s) G Y) := by
  rw [← Tu_zero, ← Tu_zero]
  exact rows_commute 0 0 G Y

end Two

end Kpz.Rows.Finite
