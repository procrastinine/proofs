import Kpz.LaxFamily.PermLax
import Kpz.Rows.Finite.Commute
import Kpz.Inputs.Pieri

/-!
# The permutation chain: (R3)

(R3) for the permutation chain (the permutation-chain example after def:lax-family: (R3) is lem:interchange). On
`Aux_s ⊗ Aux_t ⊗ V = Sym^s ⊗ Sym^t ⊗ ℂ^d`, the hypotheses of lem:interchange are Pieri's rule
(`Kpz.Inputs.pieri`), and eq:RLL at `u = v = 0` (`Kpz.Rows.Finite.PieriPair.rll_R`) reads
`𝖱 Z_s Z_t = Z_t Z_s 𝖱` with the unitary `𝖱 = 𝖱(0)` on `Sym^s ⊗ Sym^t`
(`Kpz.Rows.Finite.RdI_unitary_gen`).

* `perm_R3`: (R3) for the permutation chain.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset Kpz.Lax Polynomial
open scoped Kronecker

namespace Kpz.LaxFamily

open Kpz.CurrentBound Kpz.Inputs Kpz.Rows.Finite

/-! ### `emb23` as an algebra homomorphism -/

section Emb23

variable (ι κ κ' : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype κ'] [DecidableEq κ']

lemma emb23_zero : emb23 (ι := ι) (0 : Matrix (κ × κ') (κ × κ') ℂ) = 0 := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩; simp [emb23_apply]

variable {ι κ κ'}

lemma emb23_add (M M' : Matrix (κ × κ') (κ × κ') ℂ) :
    emb23 (ι := ι) (M + M') = emb23 M + emb23 M' := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩; simp [emb23_apply, mul_add]

lemma emb23_smul (c : ℂ) (M : Matrix (κ × κ') (κ × κ') ℂ) :
    emb23 (ι := ι) (c • M) = c • emb23 M := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩; simp [emb23_apply]

variable (ι κ κ')

/-- `emb23` as an algebra homomorphism. -/
def emb23Hom : Matrix (κ × κ') (κ × κ') ℂ →ₐ[ℂ] Matrix (ι × κ × κ') (ι × κ × κ') ℂ where
  toFun := emb23
  map_one' := emb23_one
  map_mul' := emb23_mul
  map_zero' := emb23_zero ι κ κ'
  map_add' := emb23_add
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [emb23_smul, emb23_one]

variable {ι κ κ'}

lemma emb23Hom_apply (M : Matrix (κ × κ') (κ × κ') ℂ) : emb23Hom ι κ κ' M = emb23 M := rfl

lemma emb13_auxHom (M : Matrix ι ι ℂ) :
    emb13 (κ := κ) (auxHom ι κ' M) = emb12 (κ' := κ') (auxHom ι κ M) := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩
  simp only [emb12_apply, emb13_apply, auxHom_apply, kronecker_apply, Matrix.one_apply]
  by_cases h1 : x = x' <;> by_cases h2 : y = y' <;> simp [h1, h2]

lemma emb23_auxHom (M : Matrix κ κ ℂ) :
    emb23 (ι := ι) (auxHom κ κ' M) = emb12 (κ' := κ') (siteHom ι κ M) := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩
  simp only [emb12_apply, emb23_apply, auxHom_apply, siteHom_apply, kronecker_apply,
    Matrix.one_apply]
  by_cases h1 : a = a' <;> by_cases h2 : y = y' <;> simp [h1, h2]

lemma emb13_siteHom (Y : Matrix κ' κ' ℂ) :
    emb13 (κ := κ) (siteHom ι κ' Y) = emb23 (ι := ι) (siteHom κ κ' Y) := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩
  simp only [emb13_apply, emb23_apply, siteHom_apply, kronecker_apply, Matrix.one_apply]
  by_cases h1 : a = a' <;> by_cases h2 : x = x' <;> simp [h1, h2]

/-- Reassociating `(ι × κ) × κ'` as `ι × κ × κ'`. -/
def rA : Matrix ((ι × κ) × κ') ((ι × κ) × κ') ℂ ≃ₐ[ℂ] Matrix (ι × κ × κ') (ι × κ × κ') ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodAssoc ι κ κ')

lemma rA_auxHom (X : Matrix (ι × κ) (ι × κ) ℂ) :
    rA (auxHom (ι × κ) κ' X) = emb12 X := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩
  simp [rA, emb12_apply, auxHom_apply, kronecker_apply, Matrix.one_apply]

lemma rA_siteHom (Y : Matrix κ' κ' ℂ) :
    rA (siteHom (ι × κ) κ' Y) = emb13 (κ := κ) (siteHom ι κ' Y) := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩
  simp only [rA, coe_reindexAlgEquiv, reindex_apply, submatrix_apply, Equiv.prodAssoc_symm_apply,
    emb13_apply, siteHom_apply, kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a = a' <;> by_cases h2 : x = x' <;> simp [h1, h2]

end Emb23

lemma Xop_congr {A : Type*} [Ring A] [Algebra ℂ A] {d s : ℕ} {L : GlRel A d s}
    {U U' : MU A (Fin d)} (h : ∀ a b, U.E a b = U'.E a b) : Xop L U = Xop L U' := by
  unfold Xop MU.blk; simp only [h]

/-! ### Two auxiliary spaces and one site -/

section Three

variable (d s t : ℕ)

/-- The space `Sym^s ⊗ Sym^t ⊗ ℂ^d`. -/
abbrev Tri := SymIdx d s × SymIdx d t × Fin d

/-- Generators of `Aux_s` on `Tri`. -/
abbrev LAt := (symL d s).map (emb13Hom (SymIdx d s) (SymIdx d t) (Fin d))
/-- Generators of `Aux_t` on `Tri`. -/
abbrev LBt := (symL d t).map (emb23Hom (SymIdx d s) (SymIdx d t) (Fin d))
/-- Site units on `Tri`. -/
abbrev Ut := (symU d s).map (emb13Hom (SymIdx d s) (SymIdx d t) (Fin d))

/-- Generators of `Aux_s` on `Sym^s ⊗ Sym^t`. -/
abbrev LA2 := (symRep d s).map (auxHom (SymIdx d s) (SymIdx d t))
/-- Generators of `Aux_t` on `Sym^s ⊗ Sym^t`. -/
abbrev LB2 := (symRep d t).map (siteHom (SymIdx d s) (SymIdx d t))

lemma LAt_g (a b : Fin d) : (LAt d s t).g a b = emb12 ((LA2 d s t).g a b) := by
  simp only [GlRel.map_g, emb13Hom_apply, emb13_auxHom]

lemma LBt_g (a b : Fin d) : (LBt d s t).g a b = emb12 ((LB2 d s t).g a b) := by
  simp only [GlRel.map_g, emb23Hom_apply, emb23_auxHom]

lemma Ut_E (a b : Fin d) :
    (Ut d s t).E a b = emb23 (ι := SymIdx d s) (siteHom (SymIdx d t) (Fin d) (Matrix.single a b 1)) := by
  simp only [MU.map_E, emb13Hom_apply, stdMU_E, emb13_siteHom]

lemma Ut_E' (a b : Fin d) :
    (Ut d s t).E a b = rA (siteHom (SAB d s t) (Fin d) (Matrix.single a b 1)) := by
  rw [rA_siteHom]; rfl

lemma gTot_eq (a b : Fin d) : (LA2 d s t).g a b + (LB2 d s t).g a b = gTot d s t a b := rfl

lemma LAB_g (a b : Fin d) :
    (LAt d s t).g a b + (LBt d s t).g a b = emb12Hom _ _ (Fin d) (gTot d s t a b) := by
  rw [LAt_g, LBt_g, emb12Hom_apply, ← emb12_add, gTot_eq]

lemma commU_At : CommU (LAt d s t) (Ut d s t) := by
  intro a b x y
  change emb13Hom _ _ _ _ * emb13Hom _ _ _ _ = emb13Hom _ _ _ _ * emb13Hom _ _ _ _
  rw [← map_mul, ← map_mul, symCommU d s a b x y]

lemma commU_Bt : CommU (LBt d s t) (Ut d s t) := by
  intro a b x y
  have hE : (Ut d s t).E x y = emb23Hom (SymIdx d s) (SymIdx d t) (Fin d) ((symU d t).E x y) := by
    rw [Ut_E, emb23Hom_apply]; rfl
  rw [hE]
  change emb23Hom _ _ _ _ * emb23Hom _ _ _ _ = emb23Hom _ _ _ _ * emb23Hom _ _ _ _
  rw [← map_mul, ← map_mul, symCommU d t a b x y]

lemma cABt (a b c e : Fin d) : Commute ((LAt d s t).g a b) ((LBt d s t).g c e) := by
  rw [LAt_g, LBt_g]
  show _ * _ = _ * _
  rw [← emb12_mul, ← emb12_mul]
  congr 1
  exact aux_site_comm _ _

lemma casAB : icCas ((LAt d s t).g + (LBt d s t).g) = emb12Hom _ _ (Fin d) (CtotM d s t) := by
  rw [CtotM, icCas_map]
  congr 1
  funext a b
  exact LAB_g d s t a b

lemma rA_icCas (g : Fin d → Fin d → Matrix ((SymIdx d s × SymIdx d t) × Fin d)
    ((SymIdx d s × SymIdx d t) × Fin d) ℂ) : rA (icCas g) = icCas (fun a b => rA (g a b)) := by
  simp [icCas, map_sum, map_mul]

lemma casABU : icCas ((LAt d s t).g + (LBt d s t).g + (Ut d s t).E) = rA (CtotS d s t) := by
  rw [CtotS, rA_icCas]
  congr 1
  funext a b
  simp only [Pi.add_apply, map_add, LAB_g, Ut_E', rA_auxHom, emb12Hom_apply]

lemma pieriPairT [NeZero d] : PieriPair (LAt d s t) (LBt d s t) (Ut d s t) where
  cA := commU_At d s t
  cB := commU_Bt d s t
  cAB := cABt d s t
  hP1 := by rw [casAB, aeval_algHom_apply, (Kpz.Inputs.pieri NeZero.one_le s t).hP1, map_zero]
  hP2 := fun l hl => by
    rw [casABU, casAB, aeval_algHom_apply, aeval_algHom_apply, emb12Hom_apply, ← rA_auxHom,
      ← map_mul]
    · rw [(Kpz.Inputs.pieri NeZero.one_le s t).hP2 l hl, map_zero]

/-- The unitary `𝖱 = 𝖱(0)` of lem:interchange on `Sym^s ⊗ Sym^t`. -/
def Ric : Matrix (SAB d s t) (SAB d s t) ℂ :=
  RdI (icS s t) (omC s t) (icOm (LA2 d s t).g (LB2 d s t).g) (s + t) 0

lemma Ric_emb : emb12 (κ' := Fin d) (Ric d s t)
    = RdI (icS s t) (omC s t) (icOm (LAt d s t).g (LBt d s t).g) (s + t) 0 := by
  rw [Ric, ← emb12Hom_apply, RdI_map, icOm_map]
  congr 2
  · funext a b; rw [LAt_g, emb12Hom_apply]
  · funext a b; rw [LBt_g, emb12Hom_apply]

lemma Ric_unitary [NeZero d] : Ric d s t * (Ric d s t)ᴴ = 1 := by
  have hc : ∀ a b c e, Commute ((LA2 d s t).g a b) ((LB2 d s t).g c e) := fun a b c e =>
    aux_site_comm _ _
  have hS := spec_of hc (by
    have : (LA2 d s t).g + (LB2 d s t).g = gTot d s t := rfl
    rw [this, ← CtotM, (Kpz.Inputs.pieri NeZero.one_le s t).hP1])
  have hA : StarG (LA2 d s t) := fun a b => by
    rw [GlRel.map_g, GlRel.map_g, star_auxHom, symRep_star]
  have hB : StarG (LB2 d s t) := fun a b => by
    rw [GlRel.map_g, GlRel.map_g, star_siteHom, symRep_star]
  have h := (RdI_unitary_gen hc hS hA hB 0).2
  rw [star_eq_conjTranspose] at h
  exact h

end Three

/-! ### (R3) -/

variable {N d : ℕ} {S : Setting N d}

/-- (R3) for the permutation chain. -/
theorem perm_R3 (hS : IsDefiningSU S) : (permData S hS).R3 := by
  intro s t _ _
  have hd : 1 ≤ d := by have := S.two_le; omega
  haveI : NeZero d := ⟨by omega⟩
  refine ⟨Ric d s t, Ric_unitary d s t, ?_⟩
  have h := (pieriPairT d s t).rll_R 0 0 0 (by ring)
  rw [← Ric_emb] at h
  have hZA : Zop (LAt d s t) (Ut d s t) = emb13 ((permData S hS).Z s) := by
    rw [permData_Z]; exact Zop_map _ _ _
  have hU : ∀ a b, (Ut d s t).E a b
      = ((symU d t).map (emb23Hom (SymIdx d s) (SymIdx d t) (Fin d))).E a b := by
    intro a b; rw [Ut_E, MU.map_E, emb23Hom_apply]; rfl
  have hZB : Zop (LBt d s t) (Ut d s t) = emb23 ((permData S hS).Z t) := by
    calc Zop (LBt d s t) (Ut d s t)
        = Zop (LBt d s t) ((symU d t).map (emb23Hom (SymIdx d s) (SymIdx d t) (Fin d))) := by
          unfold Zop; rw [Xop_congr hU]
      _ = emb23Hom (SymIdx d s) (SymIdx d t) (Fin d) (Zop (symL d t) (symU d t)) := Zop_map _ _ _
      _ = emb23 ((permData S hS).Z t) := by rw [emb23Hom_apply, permData_Z]
  unfold Rop at h
  rw [hZA, hZB] at h
  simp only [Complex.ofReal_zero, zero_smul, zero_add, smul_mul_smul_comm, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul] at h
  set c : ℂ := ((Real.sqrt (Kpz.Wu s 0))⁻¹ : ℝ) * ((Real.sqrt (Kpz.Wu t 0))⁻¹ : ℝ)
    * (Complex.I * Complex.I) with hc
  have hc0 : c ≠ 0 := by
    have h1 : 0 < Kpz.Wu s 0 := by unfold Kpz.Wu; positivity
    have h2 : 0 < Kpz.Wu t 0 := by unfold Kpz.Wu; positivity
    rw [hc, Complex.I_mul_I]
    have : (((Real.sqrt (Kpz.Wu s 0))⁻¹ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (inv_pos.mpr (Real.sqrt_pos.mpr h1)).ne'
    have : (((Real.sqrt (Kpz.Wu t 0))⁻¹ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (inv_pos.mpr (Real.sqrt_pos.mpr h2)).ne'
    simp_all
  have h' : emb12 (Ric d s t) * (emb13 ((permData S hS).Z s) * emb23 ((permData S hS).Z t))
      = emb23 ((permData S hS).Z t) * emb13 ((permData S hS).Z s) * emb12 (Ric d s t) := by
    have h2 : c • (emb12 (Ric d s t) * (emb13 ((permData S hS).Z s) * emb23 ((permData S hS).Z t)))
        = c • (emb23 ((permData S hS).Z t) * emb13 ((permData S hS).Z s) * emb12 (Ric d s t)) := by
      rw [hc]
      convert h using 2 <;> ring
    exact smul_right_injective _ hc0 h2
  rw [h', Matrix.mul_assoc, ← emb12_mul, Ric_unitary d s t, emb12_one, Matrix.mul_one]

end Kpz.LaxFamily
