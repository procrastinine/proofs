import Kpz.Rows.Finite.Embed

/-!
# `Kpz.Rows.Finite`: the three embeddings of the register–site model

* `sEmb j : Mt d s n → MR d s n r` — operators on `Aux^{⊗n} ⊗ ℂ^d` placed at site `j`
  (`sEmb_aux`, `sEmb_site`, `sEmb_Rr`: the stacked gate `𝐕` goes to `𝐕_j`);
* `rEmb k : Matrix (Big d s r) → MR d s n r` — the single-auxiliary model of `Kpz.Lax` placed at
  register `k` (`rEmb_aux`, `rEmb_site`, `rEmb_R`, `Vb_ptr_rEmb`);
* `xEmb : MR d s n R → MR d s n (R + k)` — `k` more sites on the right (`xEmb_aux`, `xEmb_site`,
  `xEmb_sEmb`, `xEmb_Rb`), and `padR : Alg_{[0,R)} → Alg_{[0,R+k)}`, `Y ↦ Y ⊗ 1`.
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker

namespace Kpz.Rows.Finite

open Kpz.CurrentBound

open Kpz.Lax

/-! ### Updates -/

lemma update_iff {r : ℕ} {α : Type*} (c c' : Fin r → α) (j : Fin r) :
    c' = Function.update c j (c' j) ↔ ∀ l, l ≠ j → c' l = c l := by
  constructor
  · intro h l hl
    rw [h, Function.update_of_ne hl]
  · intro h; funext l
    by_cases hl : l = j
    · subst hl; simp
    · rw [Function.update_of_ne hl]; exact h l hl

lemma eq_iff_update {r : ℕ} {α : Type*} (c c' : Fin r → α) (j : Fin r) :
    c = c' ↔ c' = Function.update c j (c' j) ∧ c j = c' j := by
  rw [update_iff]
  constructor
  · rintro rfl; exact ⟨fun _ _ => rfl, rfl⟩
  · rintro ⟨h1, h2⟩; funext l
    by_cases hl : l = j
    · subst hl; exact h2
    · exact (h1 l hl).symm

lemma rest_eq_iff {r : ℕ} {α : Type*} (j : Fin r) (c c' : Fin r → α) :
    ((fun i : {i // i ≠ j} => c i) = fun i : {i // i ≠ j} => c' i) ↔
      c' = Function.update c j (c' j) := by
  rw [update_iff]
  constructor
  · intro h l hl; exact (congrFun h ⟨l, hl⟩).symm
  · intro h; funext i; exact (h i i.2).symm

variable {d s n r : ℕ} [NeZero d]

/-! ### The site embedding -/

/-- `Reg × Cfg d r ≃ (Reg × Fin d) × (the other sites)`, splitting off site `j`. -/
def eS (j : Fin r) : BigR d s n r ≃ BigF d s n × ({i // i ≠ j} → Fin d) :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.piSplitAt j (fun _ => Fin d))).trans
    (Equiv.prodAssoc _ _ _).symm

lemma eS_apply (j : Fin r) (ρ : Reg d s n) (c : Cfg d r) :
    eS (s := s) j (ρ, c) = ((ρ, c j), fun i : {i // i ≠ j} => c i) := rfl

/-- Operators on `Aux^{⊗n} ⊗ ℂ^d` placed at site `j`. -/
def sEmb (j : Fin r) : Mt d s n →ₐ[ℂ] MR d s n r := embA (eS j)

lemma sEmb_apply (j : Fin r) (Z : Mt d s n) (ρ ρ' : Reg d s n) (c c' : Cfg d r) :
    sEmb j Z (ρ, c) (ρ', c')
      = if c' = Function.update c j (c' j) then Z (ρ, c j) (ρ', c' j) else 0 := by
  rw [sEmb, embA_apply, eS_apply, eS_apply]
  by_cases h : c' = Function.update c j (c' j)
  · rw [if_pos ((rest_eq_iff j c c').2 h), if_pos h, mul_one]
  · rw [if_neg (fun h' => h ((rest_eq_iff j c c').1 h')), if_neg h, mul_zero]

lemma sEmb_aux (j : Fin r) (M : Matrix (Reg d s n) (Reg d s n) ℂ) :
    sEmb j (auxHom (Reg d s n) (Fin d) M) = auxHom (Reg d s n) (Cfg d r) M := by
  ext ⟨ρ, c⟩ ⟨ρ', c'⟩
  rw [sEmb_apply]
  simp only [auxHom_apply, kronecker_apply, Matrix.one_apply]
  by_cases h : c = c'
  · subst h; simp
  · rw [if_neg h, mul_zero]
    have := (eq_iff_update c c' j).not.mp h
    by_cases h1 : c' = Function.update c j (c' j)
    · rw [if_pos h1, if_neg (fun h2 => this ⟨h1, h2⟩), mul_zero]
    · rw [if_neg h1]

lemma sEmb_site (j : Fin r) (o : Matrix (Fin d) (Fin d) ℂ) :
    sEmb j (siteHom (Reg d s n) (Fin d) o) = siteHom (Reg d s n) (Cfg d r) (loc j o) := by
  ext ⟨ρ, c⟩ ⟨ρ', c'⟩
  rw [sEmb_apply]
  simp only [siteHom_apply, kronecker_apply, Matrix.one_apply, loc_apply]
  split_ifs <;> simp

lemma sEmb_Rr (j : Fin r) (k : Fin n) : sEmb j (Rr (d := d) (s := s) k) = Rb k j := by
  rw [Rr, ← Rop_map]
  refine Rop_congr (fun a b => ?_) (fun a b => ?_) 0
  · rw [GlRel.map_g, Lr_g, sEmb_aux, Lb_g]
  · rw [MU.map_E, Us_E, sEmb_site, Ub_E]; rfl

/-- The stacked gate `𝐕_j = R^{(n-1)}_j ⋯ R^{(0)}_j` at site `j`. -/
def Vj (j : Fin r) : MR d s n r := (((List.finRange n).reverse).map (fun k => Rb (d := d) (s := s) k j)).prod

lemma sEmb_Vst (j : Fin r) : sEmb j (Vst d s n) = Vj (d := d) (s := s) j := by
  unfold Vst
  rw [map_list_prod, List.map_map, Vj]
  congr 1
  apply List.map_congr_left
  intro k _
  exact sEmb_Rr j k

lemma sEmb_comm {i j : Fin r} (hij : i ≠ j) (Z : Mt d s n) : (Ub i).Comm (sEmb j Z) := by
  refine kron_induction (α := Reg d s n) (β := Fin d) (sEmb j) (Ub i).Comm
    (MU.comm_zero _) (fun x y hx hy => MU.comm_add _ hx hy) (fun c x hx => MU.comm_smul _ c hx)
    (fun M Y => ?_) Z
  rw [sEmb_aux, sEmb_site]
  refine MU.comm_mul _ (fun a b => ?_) (fun a b => ?_)
  · rw [Ub_E]; exact aux_site_comm _ _
  · rw [Ub_E, ← map_mul, ← map_mul, loc_comm (Ne.symm hij)]

lemma sEmb_ptr (j : Fin r) (Z : Mt d s n) :
    (Ub j).ptr (sEmb j Z) = sEmb j ((Us (d := d) (s := s) (n := n)).ptr Z) := by
  rw [← MU.ptr_map]
  refine MU.ptr_congr (fun a b => ?_) _
  rw [MU.map_E, Us_E, sEmb_site, Ub_E]; rfl

lemma trace_sEmb (j : Fin r) (Z : Mt d s n) :
    trace (sEmb j Z) = ((d : ℂ) ^ (r - 1)) * trace Z := by
  rw [sEmb, trace_embA]
  congr 1
  simp

/-! ### The register embedding -/

/-- `((a, b), c) ↦ ((a, c), b)`. -/
def swap23 (α β γ : Type*) : (α × β) × γ ≃ (α × γ) × β :=
  (Equiv.prodAssoc α β γ).trans
    ((Equiv.prodCongr (Equiv.refl α) (Equiv.prodComm β γ)).trans (Equiv.prodAssoc α γ β).symm)

/-- `Reg × Cfg d r ≃ (Aux × Cfg d r) × (the other registers)`, splitting off register `k`. -/
def eR (k : Fin n) : BigR d s n r ≃ Big d s r × ({i // i ≠ k} → SymIdx d s) :=
  (Equiv.prodCongr (Equiv.piSplitAt k (fun _ => SymIdx d s)) (Equiv.refl (Cfg d r))).trans
    (swap23 _ _ _)

lemma eR_apply (k : Fin n) (ρ : Reg d s n) (c : Cfg d r) :
    eR (d := d) (s := s) k (ρ, c) = ((ρ k, c), fun i : {i // i ≠ k} => ρ i) := rfl

/-- The single-auxiliary model placed at register `k`. -/
def rEmb (k : Fin n) : Matrix (Big d s r) (Big d s r) ℂ →ₐ[ℂ] MR d s n r := embA (eR k)

lemma rEmb_apply (k : Fin n) (Z : Matrix (Big d s r) (Big d s r) ℂ) (ρ ρ' : Reg d s n)
    (c c' : Cfg d r) :
    rEmb k Z (ρ, c) (ρ', c')
      = if ρ' = Function.update ρ k (ρ' k) then Z (ρ k, c) (ρ' k, c') else 0 := by
  rw [rEmb, embA_apply, eR_apply, eR_apply]
  by_cases h : ρ' = Function.update ρ k (ρ' k)
  · rw [if_pos ((rest_eq_iff k ρ ρ').2 h), if_pos h, mul_one]
  · rw [if_neg (fun h' => h ((rest_eq_iff k ρ ρ').1 h')), if_neg h, mul_zero]

lemma rEmb_aux (k : Fin n) (M : Matrix (SymIdx d s) (SymIdx d s) ℂ) :
    rEmb (r := r) k (auxHom (SymIdx d s) (Cfg d r) M)
      = auxHom (Reg d s n) (Cfg d r) (loc k M) := by
  ext ⟨ρ, c⟩ ⟨ρ', c'⟩
  rw [rEmb_apply]
  simp only [auxHom_apply, kronecker_apply, Matrix.one_apply, loc_apply]
  split_ifs <;> simp

lemma rEmb_site (k : Fin n) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    rEmb (s := s) k (siteHom (SymIdx d s) (Cfg d r) Y) = siteHom (Reg d s n) (Cfg d r) Y := by
  ext ⟨ρ, c⟩ ⟨ρ', c'⟩
  rw [rEmb_apply]
  simp only [siteHom_apply, kronecker_apply, Matrix.one_apply]
  by_cases h : ρ = ρ'
  · subst h; simp
  · rw [if_neg h, zero_mul]
    have := (eq_iff_update ρ ρ' k).not.mp h
    by_cases h1 : ρ' = Function.update ρ k (ρ' k)
    · rw [if_pos h1, if_neg (fun h2 => this ⟨h1, h2⟩), zero_mul]
    · rw [if_neg h1]

lemma rEmb_R (k : Fin n) (j : Fin r) : rEmb k ((Fc d s r).R j) = Rb k j := by
  rw [Fc_R, ← Rop_map]
  refine Rop_congr (fun a b => ?_) (fun a b => ?_) 0
  · exact rEmb_aux k ((symRep d s).g a b)
  · exact rEmb_site k (loc j (eu a b))

lemma Vb_ptr_rEmb (k : Fin n) (Z : Matrix (Big d s r) (Big d s r) ℂ) :
    (Vb k).ptr (rEmb k Z) = siteHom (Reg d s n) (Cfg d r) (ptrA Z) := by
  have h : (Vb k).ptr (rEmb k Z) = rEmb k ((Fc d s r).V.ptr Z) := by
    rw [← MU.ptr_map]
    refine MU.ptr_congr (fun a b => ?_) _
    exact (rEmb_aux k (eu a b)).symm
  rw [h, show (Fc d s r).V.ptr Z = siteHom _ _ (ptrA Z) from stdMU_ptr Z, rEmb_site]

lemma rEmb_comm {i k : Fin n} (hik : i ≠ k) (Z : Matrix (Big d s r) (Big d s r) ℂ) :
    (Vb (d := d) (s := s) i).Comm (rEmb k Z) := by
  refine kron_induction (α := SymIdx d s) (β := Cfg d r) (rEmb k) (Vb i).Comm
    (MU.comm_zero _) (fun x y hx hy => MU.comm_add _ hx hy) (fun c x hx => MU.comm_smul _ c hx)
    (fun M Y => ?_) Z
  rw [rEmb_aux, rEmb_site]
  refine MU.comm_mul _ (fun a b => ?_) (fun a b => ?_)
  · rw [Vb_E, ← map_mul, ← map_mul, loc_comm (Ne.symm hik)]
  · rw [Vb_E]; exact (aux_site_comm _ _).symm

/-! ### Extension by sites on the right -/

section Ext

variable {R k : ℕ}

lemma castAdd_ne_natAdd (i : Fin R) (j : Fin k) : Fin.castAdd k i ≠ Fin.natAdd R j := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.coe_castAdd, Fin.coe_natAdd] at this
  omega

/-- `Cfg d (R + k) ≃ Cfg d R × Cfg d k`. -/
def eC : Cfg d (R + k) ≃ Cfg d R × Cfg d k :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl (Fin d))).trans
    (Equiv.sumArrowEquivProdArrow (Fin R) (Fin k) (Fin d))

lemma eC_apply (c : Cfg d (R + k)) :
    eC c = (fun i => c (Fin.castAdd k i), fun i => c (Fin.natAdd R i)) := rfl

/-- `Y ↦ Y ⊗ 1` from the sites `[0, R)` to `[0, R + k)`. -/
def padR (k : ℕ) : Matrix (Cfg d R) (Cfg d R) ℂ →ₐ[ℂ] Matrix (Cfg d (R + k)) (Cfg d (R + k)) ℂ :=
  embA eC

lemma padR_apply (Y : Matrix (Cfg d R) (Cfg d R) ℂ) (c c' : Cfg d (R + k)) :
    padR k Y c c' = Y (fun i => c (Fin.castAdd k i)) (fun i => c' (Fin.castAdd k i))
      * (if (fun i => c (Fin.natAdd R i)) = (fun i => c' (Fin.natAdd R i)) then 1 else 0) := by
  rw [padR, embA_apply, eC_apply, eC_apply]

lemma eq_iff_split (c c' : Cfg d (R + k)) :
    c = c' ↔ (fun i => c (Fin.castAdd k i)) = (fun i => c' (Fin.castAdd k i))
      ∧ (fun i => c (Fin.natAdd R i)) = (fun i => c' (Fin.natAdd R i)) := by
  rw [← (eC (d := d) (R := R) (k := k)).apply_eq_iff_eq, eC_apply, eC_apply, Prod.ext_iff]

lemma update_castAdd_iff (c c' : Cfg d (R + k)) (j : Fin R) :
    c' = Function.update c (Fin.castAdd k j) (c' (Fin.castAdd k j)) ↔
      (fun i => c' (Fin.castAdd k i))
          = Function.update (fun i => c (Fin.castAdd k i)) j (c' (Fin.castAdd k j))
        ∧ (fun i => c (Fin.natAdd R i)) = (fun i => c' (Fin.natAdd R i)) := by
  rw [update_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · funext i
      by_cases hi : i = j
      · subst hi; simp
      · rw [Function.update_of_ne hi]
        exact h _ (fun e => hi (Fin.castAdd_injective _ _ e))
    · funext i
      exact (h _ (fun e => castAdd_ne_natAdd _ _ e.symm)).symm
  · rintro ⟨h1, h2⟩ l hl
    induction l using Fin.addCases with
    | left i =>
      have hi : i ≠ j := fun e => hl (e ▸ rfl)
      have := congrFun h1 i
      rw [Function.update_of_ne hi] at this
      exact this
    | right i => exact (congrFun h2 i).symm

lemma update_natAdd_iff (c c' : Cfg d (R + k)) (j : Fin k) :
    c' = Function.update c (Fin.natAdd R j) (c' (Fin.natAdd R j)) ↔
      (fun i => c (Fin.castAdd k i)) = (fun i => c' (Fin.castAdd k i))
        ∧ (fun i => c' (Fin.natAdd R i))
          = Function.update (fun i => c (Fin.natAdd R i)) j (c' (Fin.natAdd R j)) := by
  rw [update_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · funext i
      exact (h _ (fun e => castAdd_ne_natAdd _ _ e)).symm
    · funext i
      by_cases hi : i = j
      · subst hi; simp
      · rw [Function.update_of_ne hi]
        exact h _ (fun e => hi (Fin.natAdd_injective _ _ e))
  · rintro ⟨h1, h2⟩ l hl
    induction l using Fin.addCases with
    | left i => exact (congrFun h1 i).symm
    | right i =>
      have hi : i ≠ j := fun e => hl (e ▸ rfl)
      have := congrFun h2 i
      rw [Function.update_of_ne hi] at this
      exact this

lemma padR_loc (j : Fin R) (o : Matrix (Fin d) (Fin d) ℂ) :
    padR k (loc j o) = loc (Fin.castAdd k j) o := by
  ext c c'
  rw [padR_apply, loc_apply, loc_apply]
  by_cases h : c' = Function.update c (Fin.castAdd k j) (c' (Fin.castAdd k j))
  · rw [if_pos h]
    obtain ⟨h1, h2⟩ := (update_castAdd_iff c c' j).1 h
    rw [if_pos h1, if_pos h2, mul_one]
  · rw [if_neg h]
    by_cases h2 : (fun i => c (Fin.natAdd R i)) = (fun i => c' (Fin.natAdd R i))
    · rw [if_pos h2, mul_one, if_neg (fun h1 => h ((update_castAdd_iff c c' j).2 ⟨h1, h2⟩))]
    · rw [if_neg h2, mul_zero]

/-- `loc (natAdd R i) o = 1 ⊗ loc i o` under `eC`. -/
lemma loc_natAdd (i : Fin k) (o : Matrix (Fin d) (Fin d) ℂ) :
    loc (Fin.natAdd R i) o
      = (siteHom (Cfg d R) (Cfg d k) (loc i o)).submatrix eC eC := by
  ext c c'
  rw [submatrix_apply, siteHom_apply, eC_apply, eC_apply, kronecker_apply, Matrix.one_apply, loc_apply,
    loc_apply]
  by_cases h : c' = Function.update c (Fin.natAdd R i) (c' (Fin.natAdd R i))
  · rw [if_pos h]
    obtain ⟨h1, h2⟩ := (update_natAdd_iff c c' i).1 h
    rw [if_pos h1, if_pos h2, one_mul]
  · rw [if_neg h]
    by_cases h1 : (fun i => c (Fin.castAdd k i)) = (fun i => c' (Fin.castAdd k i))
    · rw [if_pos h1, one_mul, if_neg (fun h2 => h ((update_natAdd_iff c c' i).2 ⟨h1, h2⟩))]
    · rw [if_neg h1, zero_mul]

lemma padR_comm_loc (i : Fin k) (o : Matrix (Fin d) (Fin d) ℂ) (Y : Matrix (Cfg d R) (Cfg d R) ℂ) :
    padR k Y * loc (Fin.natAdd R i) o = loc (Fin.natAdd R i) o * padR k Y := by
  rw [loc_natAdd]
  have hY : padR k Y = (auxHom (Cfg d R) (Cfg d k) Y).submatrix eC eC := rfl
  rw [hY, submatrix_mul_equiv, submatrix_mul_equiv, aux_site_comm]

/-- `Reg × Cfg d (R + k) ≃ (Reg × Cfg d R) × Cfg d k`. -/
def eX : BigR d s n (R + k) ≃ BigR d s n R × Cfg d k :=
  (Equiv.prodCongr (Equiv.refl _) eC).trans (Equiv.prodAssoc _ _ _).symm

lemma eX_apply (ρ : Reg d s n) (c : Cfg d (R + k)) :
    eX (s := s) (ρ, c) = ((ρ, fun i => c (Fin.castAdd k i)), fun i => c (Fin.natAdd R i)) := by
  simp [eX, eC_apply]

/-- `k` more sites on the right. -/
def xEmb : MR d s n R →ₐ[ℂ] MR d s n (R + k) := embA eX

lemma xEmb_site (Y : Matrix (Cfg d R) (Cfg d R) ℂ) :
    xEmb (s := s) (n := n) (k := k) (siteHom (Reg d s n) (Cfg d R) Y)
      = siteHom (Reg d s n) (Cfg d (R + k)) (padR k Y) := by
  ext ⟨ρ, c⟩ ⟨ρ', c'⟩
  rw [xEmb, embA_apply, eX_apply, eX_apply]
  simp only [siteHom_apply, kronecker_apply, Matrix.one_apply, padR_apply]
  split_ifs <;> simp

lemma xEmb_aux (M : Matrix (Reg d s n) (Reg d s n) ℂ) :
    xEmb (d := d) (k := k) (auxHom (Reg d s n) (Cfg d R) M)
      = auxHom (Reg d s n) (Cfg d (R + k)) M := by
  ext ⟨ρ, c⟩ ⟨ρ', c'⟩
  rw [xEmb, embA_apply, eX_apply, eX_apply]
  simp only [auxHom_apply, kronecker_apply, Matrix.one_apply]
  by_cases h : c = c'
  · subst h; simp
  · rw [if_neg h, mul_zero]
    have := (eq_iff_split c c').not.mp h
    by_cases h1 : (fun i => c (Fin.castAdd k i)) = (fun i => c' (Fin.castAdd k i))
    · rw [if_pos h1, mul_one, if_neg (fun h2 => this ⟨h1, h2⟩), mul_zero]
    · rw [if_neg h1, mul_zero, zero_mul]

lemma xEmb_Rb (k' : Fin n) (j : Fin R) :
    xEmb (k := k) (Rb (d := d) (s := s) k' j) = Rb k' (Fin.castAdd k j) := by
  rw [Rb, ← Rop_map]
  refine Rop_congr (fun a b => ?_) (fun a b => ?_) 0
  · rw [GlRel.map_g, Lb_g, xEmb_aux, Lb_g]
  · rw [MU.map_E, Ub_E, xEmb_site, padR_loc, Ub_E]

lemma xEmb_Vj (j : Fin R) :
    xEmb (k := k) (Vj (d := d) (s := s) (n := n) j) = Vj (Fin.castAdd k j) := by
  rw [Vj, map_list_prod, List.map_map, Vj]
  congr 1
  apply List.map_congr_left
  intro k' _
  exact xEmb_Rb k' j

lemma xEmb_sEmb (j : Fin R) (Z : Mt d s n) :
    xEmb (k := k) (sEmb j Z) = sEmb (Fin.castAdd k j) Z := by
  have := algHom_ext_kron ((xEmb (k := k)).comp (sEmb j)) (sEmb (Fin.castAdd k j))
    (fun M => by rw [AlgHom.comp_apply, sEmb_aux, sEmb_aux, xEmb_aux])
    (fun Y => by rw [AlgHom.comp_apply, sEmb_site, sEmb_site, xEmb_site, padR_loc]) Z
  exact this

lemma xEmb_comm (i : Fin k) (Z : MR d s n R) :
    (Ub (s := s) (n := n) (Fin.natAdd R i)).Comm (xEmb Z) := by
  refine kron_induction (α := Reg d s n) (β := Cfg d R) (xEmb (d := d) (s := s) (n := n) (k := k))
    (Ub (Fin.natAdd R i)).Comm
    (MU.comm_zero _) (fun x y hx hy => MU.comm_add _ hx hy) (fun c x hx => MU.comm_smul _ c hx)
    (fun M Y => ?_) Z
  rw [xEmb_aux, xEmb_site]
  refine MU.comm_mul _ (fun a b => ?_) (fun a b => ?_)
  · rw [Ub_E]; exact aux_site_comm _ _
  · rw [Ub_E, ← map_mul, ← map_mul, padR_comm_loc]

lemma xEmb_ptr (j : Fin R) (Z : MR d s n R) :
    (Ub (Fin.castAdd k j)).ptr (xEmb Z) = xEmb ((Ub (s := s) (n := n) j).ptr Z) := by
  rw [← MU.ptr_map]
  refine MU.ptr_congr (fun a b => ?_) _
  rw [MU.map_E, Ub_E, Ub_E, xEmb_site, padR_loc]

lemma trace_xEmb (Z : MR d s n R) :
    trace (xEmb (k := k) Z) = ((d : ℂ) ^ k) * trace Z := by
  rw [xEmb, trace_embA]
  congr 1
  simp

lemma padR_ptr (j : Fin R) (Y : Matrix (Cfg d R) (Cfg d R) ℂ) :
    (siteMU (Fin.castAdd k j)).ptr (padR k Y) = padR k ((siteMU j).ptr Y) := by
  rw [← MU.ptr_map]
  refine MU.ptr_congr (fun a b => ?_) _
  rw [MU.map_E, siteMU_E, siteMU_E, padR_loc]

lemma padR_comm (i : Fin k) (Y : Matrix (Cfg d R) (Cfg d R) ℂ) :
    (siteMU (Fin.natAdd R i)).Comm (padR k Y) := by
  intro a b
  rw [siteMU_E]
  exact padR_comm_loc i _ Y

end Ext

end Kpz.Rows.Finite
