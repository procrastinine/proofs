import Kpz.LaxFamily.PermAux

/-!
# The permutation chain: the Lax data and (R1), (R2), (R8)

`permData` is the family of the permutation-chain example after def:lax-family: `Aux_s = Sym^s ℂ^d` (`symAux`), `κ_X = 2`,
`c_s = s/d - (s-1)/2`, `W_s = (s+1)²/4`.

* `permData_Z`: `Z_s` is Part I's `Z` (`symZ`).
* `perm_R1`: (R1) is lem:lax-algebra(i) (`Kpz.Lax.Z_mul_Z`).
* `perm_R2`: (R2) is lem:lax-algebra(iv) on `Aux_s ⊗ V ⊗ V` (`Kpz.Lax.swap_lin`,
  `Kpz.Lax.lax_iv`), transported along the embeddings `emb12`, `emb13`, `emb23`.
* `perm_R8`: (R8) with `σ = 1/2`, `Γ = 1/(d+1)`, and `κ = 1`, `γ_s = s(s+d)/(d+1)`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset Kpz.Lax
open scoped Kronecker

namespace Kpz.LaxFamily

open Kpz.CurrentBound

/-! ### The embeddings as algebra homomorphisms -/

section EmbHom

variable (ι κ κ' : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype κ'] [DecidableEq κ']

lemma emb12_zero : emb12 (κ' := κ') (0 : Matrix (ι × κ) (ι × κ) ℂ) = 0 := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩; simp [emb12_apply]

lemma emb13_zero : emb13 (κ := κ) (0 : Matrix (ι × κ') (ι × κ') ℂ) = 0 := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩; simp [emb13_apply]

/-- `emb12` as an algebra homomorphism. -/
def emb12Hom : Matrix (ι × κ) (ι × κ) ℂ →ₐ[ℂ] Matrix (ι × κ × κ') (ι × κ × κ') ℂ where
  toFun := emb12
  map_one' := emb12_one
  map_mul' := emb12_mul
  map_zero' := emb12_zero ι κ κ'
  map_add' := emb12_add
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [emb12_smul, emb12_one]

/-- `emb13` as an algebra homomorphism. -/
def emb13Hom : Matrix (ι × κ') (ι × κ') ℂ →ₐ[ℂ] Matrix (ι × κ × κ') (ι × κ × κ') ℂ where
  toFun := emb13
  map_one' := emb13_one
  map_mul' := emb13_mul
  map_zero' := emb13_zero ι κ κ'
  map_add' := emb13_add
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [emb13_smul, emb13_one]

variable {ι κ κ'}

lemma emb12Hom_apply (M : Matrix (ι × κ) (ι × κ) ℂ) : emb12Hom ι κ κ' M = emb12 M := rfl
lemma emb13Hom_apply (M : Matrix (ι × κ') (ι × κ') ℂ) : emb13Hom ι κ κ' M = emb13 M := rfl

end EmbHom

section EmbFacts

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma emb12_kron_one (M : Matrix ι ι ℂ) :
    emb12 (κ' := κ) (M ⊗ₖ (1 : Matrix κ κ ℂ)) = emb13 (κ := κ) (M ⊗ₖ (1 : Matrix κ κ ℂ)) := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩
  simp only [emb12_apply, emb13_apply, kronecker_apply, Matrix.one_apply]
  by_cases h1 : x = x' <;> by_cases h2 : y = y' <;> simp [h1, h2]

lemma emb12_one_kron (Y : Matrix κ κ ℂ) :
    emb12 (κ' := κ) ((1 : Matrix ι ι ℂ) ⊗ₖ Y) = emb23 (Y ⊗ₖ (1 : Matrix κ κ ℂ)) := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩
  simp only [emb12_apply, emb23_apply, kronecker_apply, Matrix.one_apply]
  by_cases h1 : a = a' <;> by_cases h2 : y = y' <;> simp [h1, h2]

lemma emb13_one_kron (Y : Matrix κ κ ℂ) :
    emb13 (κ := κ) ((1 : Matrix ι ι ℂ) ⊗ₖ Y) = emb23 ((1 : Matrix κ κ ℂ) ⊗ₖ Y) := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩
  simp only [emb13_apply, emb23_apply, kronecker_apply, Matrix.one_apply]
  by_cases h1 : a = a' <;> by_cases h2 : x = x' <;> simp [h1, h2]

lemma sum_single_kron_single :
    ∑ p, ∑ q, (Matrix.single p q (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ))
        * ((1 : Matrix κ κ ℂ) ⊗ₖ Matrix.single q p 1) = swapM := by
  simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [Matrix.sum_apply, kronecker_apply, Matrix.single_apply, swapM, of_apply]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · by_cases h1 : x = y' <;> by_cases h2 : y = x' <;> simp [h1, h2, eq_comm]
    · intro q _ hq; simp [hq]
    · simp
  · intro p _ hp; apply Finset.sum_eq_zero; intro q _; simp [hp]
  · simp

end EmbFacts

/-! ### Mapping Part I's operators along algebra homomorphisms -/

section MapOps

variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] {d s : ℕ}

lemma Xop_map (L : GlRel A d s) (U : MU A (Fin d)) (f : A →ₐ[ℂ] B) :
    Xop (L.map f) (U.map f) = f (Xop L U) := by
  unfold Xop MU.blk
  simp only [GlRel.map_g, MU.map_E, map_sum, map_mul]

lemma Zop_map (L : GlRel A d s) (U : MU A (Fin d)) (f : A →ₐ[ℂ] B) :
    Zop (L.map f) (U.map f) = f (Zop L U) := by
  unfold Zop
  rw [Xop_map, map_sub, map_smul, map_one]

end MapOps

/-! ### The Lax data -/

variable {N d : ℕ} {S : Setting N d}

variable (S) in
/-- The Lax data of the permutation chain (the permutation-chain example after def:lax-family). -/
def permData (hS : IsDefiningSU S) : LaxData S (fun s => SymIdx d s) where
  aux s := symAux S hS s
  κX := 2
  c s := (s : ℝ) / d - ((s : ℝ) - 1) / 2
  W s := ((s : ℝ) + 1) ^ 2 / 4

lemma permData_Z (hS : IsDefiningSU S) (s : ℕ) :
    (permData S hS).Z s = Zop (symL d s) (symU d s) := symZ hS s

/-- (R1) for the permutation chain (lem:lax-algebra(i)). -/
theorem perm_R1 (hS : IsDefiningSU S) : (permData S hS).R1 := by
  intro s _
  refine ⟨by simp only [permData]; positivity, ?_⟩
  rw [permData_Z, Z_mul_Z (symCommU d s)]
  rfl

/-! ### (R2) -/

section R2

variable (d s : ℕ)

/-- `G_ab` on `Aux_s ⊗ V ⊗ V`. -/
abbrev L3 := (symL d s).map (emb12Hom (SymIdx d s) (Fin d) (Fin d))
/-- Matrix units of site 1 on `Aux_s ⊗ V ⊗ V`. -/
abbrev U1 := (symU d s).map (emb12Hom (SymIdx d s) (Fin d) (Fin d))
/-- Matrix units of site 2 on `Aux_s ⊗ V ⊗ V`. -/
abbrev U2 := (symU d s).map (emb13Hom (SymIdx d s) (Fin d) (Fin d))

lemma L3_eq13 : L3 d s = (symL d s).map (emb13Hom (SymIdx d s) (Fin d) (Fin d)) := by
  have : ∀ a b, (L3 d s).g a b = ((symL d s).map (emb13Hom (SymIdx d s) (Fin d) (Fin d))).g a b := by
    intro a b
    simp only [GlRel.map_g, emb12Hom_apply, emb13Hom_apply, auxHom_apply, emb12_kron_one]
  cases h : L3 d s with
  | mk g c r t =>
    have hg : g = ((symL d s).map (emb13Hom (SymIdx d s) (Fin d) (Fin d))).g := by
      funext a b; rw [← this, h]
    subst hg; rfl

lemma U1_E (a b : Fin d) :
    (U1 d s).E a b = emb23 (Matrix.single a b 1 ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) := by
  simp only [MU.map_E, emb12Hom_apply, siteHom_apply, stdMU_E, emb12_one_kron]

lemma U2_E (a b : Fin d) :
    (U2 d s).E a b = emb23 ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Matrix.single a b 1) := by
  simp only [MU.map_E, emb13Hom_apply, siteHom_apply, stdMU_E, emb13_one_kron]

lemma U12_commutes : (U1 d s).Commutes (U2 d s) := by
  intro a b c e
  rw [U1_E, U2_E, ← emb23_mul, ← emb23_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

lemma commU_L3_U1 : CommU (L3 d s) (U1 d s) := by
  intro a b x y
  change emb12Hom _ _ _ _ * emb12Hom _ _ _ _ = emb12Hom _ _ _ _ * emb12Hom _ _ _ _
  rw [← map_mul, ← map_mul, symCommU d s a b x y]

lemma commU_L3_U2 : CommU (L3 d s) (U2 d s) := by
  rw [L3_eq13]
  intro a b x y
  change emb13Hom _ _ _ _ * emb13Hom _ _ _ _ = emb13Hom _ _ _ _ * emb13Hom _ _ _ _
  rw [← map_mul, ← map_mul, symCommU d s a b x y]

lemma swap_U12 : Lax.swap (U1 d s) (U2 d s) = emb23 swapM := by
  unfold Lax.swap
  simp only [U1_E, U2_E, ← emb23_mul]
  rw [← sum_single_kron_single]
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩
  simp only [Matrix.sum_apply, emb23_apply, Finset.mul_sum]

lemma Zop_U1 : Zop (L3 d s) (U1 d s) = emb12 (Zop (symL d s) (symU d s)) :=
  Zop_map _ _ _

lemma Zop_U2 : Zop (L3 d s) (U2 d s) = emb13 (Zop (symL d s) (symU d s)) := by
  rw [L3_eq13]; exact Zop_map _ _ _

end R2

/-- (R2) for the permutation chain: lem:lax-algebra(iv) gives `i[P_12, L_2 L_1] = L_1 - L_2`. -/
theorem perm_R2 (hS : IsDefiningSU S) (hP : S.h = swapM) : (permData S hS).R2 := by
  intro s _ u
  have hL : ∀ (f : Matrix (SymIdx d s × Fin d) (SymIdx d s × Fin d) ℂ →ₐ[ℂ]
      Matrix (SymIdx d s × Fin d × Fin d) (SymIdx d s × Fin d × Fin d) ℂ),
      f ((permData S hS).L s u) = (u : ℂ) • 1 + Complex.I • f (Zop (symL d s) (symU d s)) := by
    intro f
    rw [LaxData.L, permData_Z, map_add, map_smul, map_smul, map_one]
  have h12 : emb12 (κ' := Fin d) ((permData S hS).L s u)
      = (u : ℂ) • 1 + Complex.I • Zop (L3 d s) (U1 d s) := by
    rw [Zop_U1]; exact hL (emb12Hom _ _ _)
  have h13 : emb13 (κ := Fin d) ((permData S hS).L s u)
      = (u : ℂ) • 1 + Complex.I • Zop (L3 d s) (U2 d s) := by
    rw [Zop_U2]; exact hL (emb13Hom _ _ _)
  rw [h12, h13, hP, ← swap_U12,
    swap_lin (swap_Z1 (U12_commutes d s) (commU_L3_U1 d s) (commU_L3_U2 d s))
      (swap_Z2 (commU_L3_U1 d s) (commU_L3_U2 d s)),
    Z_comm_Z, lax_iv (U12_commutes d s) (commU_L3_U1 d s) (commU_L3_U2 d s)]
  unfold Zop
  rw [smul_smul, Complex.I_mul_I]
  module

/-! ### (R8) and the constants -/

lemma permData_cV (hS : IsDefiningSU S) (hN : 0 < N) : S.V.cT = 1 / (2 * d) :=
  hS.cV ⟨0, hN⟩

lemma permData_γ (hS : IsDefiningSU S) (hN : 0 < N) (s : ℕ) :
    (permData S hS).γ s = (s : ℝ) * ((s : ℝ) + d) / ((d : ℝ) + 1) := by
  have hd : (d : ℝ) ≠ 0 := by have := S.two_le; exact_mod_cast (show d ≠ 0 by omega)
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [LaxData.γ, permData_cV hS hN]
  change (s : ℝ) * (s + d) / (2 * d * (d + 1)) / (1 / (2 * d)) = _
  field_simp

/-- `Σ_b D^b M D^b = ½(Tr M - M/d)`. -/
lemma IsDefiningSU.sum_mul_mul (hS : IsDefiningSU S) (M : Matrix (Fin d) (Fin d) ℂ) :
    ∑ b, S.V.T b * M * S.V.T b = (1 / 2 : ℂ) • (trace M • 1 - (1 / (d : ℂ)) • M) := by
  ext i l
  have h1 : ∀ b, (S.V.T b * M * S.V.T b) i l
      = ∑ j, ∑ k, M j k * (S.V.T b i j * S.V.T b k l) := by
    intro b
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    ring
  rw [Matrix.sum_apply]
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := Fin N), ← Finset.mul_sum, hS.completeness]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, trace,
    diag_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_and]
  congr 1
  · by_cases hil : i = l
    · simp only [hil, ite_true, Finset.sum_ite_eq, Finset.mem_univ, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    · simp [hil]
  · rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single l]
      · simp; ring
      · intro k _ hk; simp [hk]
      · simp
    · intro j _ hj; apply Finset.sum_eq_zero; intro k _; simp [Ne.symm hj]
    · simp

/-- `C_adj = d` for `su(d)` with `(x, y) = 2 Tr(xy)`. -/
lemma IsDefiningSU.Cadj (hS : IsDefiningSU S) (hN : 0 < N) : S.𝔤.Cadj = d := by
  have hd : (d : ℂ) ≠ 0 := by have := S.two_le; exact_mod_cast (show d ≠ 0 by omega)
  set c : Fin N := ⟨0, hN⟩
  have hcas : S.V.cas (S.V.T c) = (d : ℂ) • S.V.T c := by
    unfold Rep.cas
    have e : ∀ b, S.V.T b * (S.V.T b * S.V.T c - S.V.T c * S.V.T b)
        - (S.V.T b * S.V.T c - S.V.T c * S.V.T b) * S.V.T b
        = S.V.T b * 1 * S.V.T b * S.V.T c - (2 : ℂ) • (S.V.T b * S.V.T c * S.V.T b)
          + S.V.T c * (S.V.T b * 1 * S.V.T b) := by
      intro b; simp only [Matrix.mul_one]; rw [two_smul]; noncomm_ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      ← Finset.smul_sum, hS.sum_mul_mul, hS.sum_mul_mul, trace_one, hS.1 c, Fintype.card_fin]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, zero_smul,
      zero_sub, smul_sub, smul_neg, sub_neg_eq_add, smul_smul, sub_mul, mul_sub]
    match_scalars; field_simp; ring
  have h := S.V.cas_T c
  rw [hcas] at h
  have hne : S.V.T c ≠ 0 := by
    intro h0
    have := hS.2.1 c c
    rw [h0, zero_mul, trace_zero, if_pos rfl] at this
    norm_num at this
  have h2 : ((d : ℂ) - S.𝔤.Cadj) • S.V.T c = 0 := by rw [sub_smul, h, sub_self]
  have h3 := (smul_eq_zero.mp h2).resolve_right hne
  have h4 : ((d : ℝ) : ℂ) = (S.𝔤.Cadj : ℂ) := by push_cast; exact sub_eq_zero.mp h3
  exact_mod_cast h4.symm

lemma permData_κ (hS : IsDefiningSU S) (hN : 0 < N) : (permData S hS).κ = 1 := by
  have hd : (d : ℝ) ≠ 0 := by have := S.two_le; exact_mod_cast (show d ≠ 0 by omega)
  rw [LaxData.κ, permData_cV hS hN, hS.Cadj hN]
  change (2 : ℝ) ^ 2 * (1 / (2 * d)) * d / 2 = 1
  field_simp

/-- (R8) for the permutation chain, with `σ = 1/2` and `Γ = 1/(d+1)`. -/
theorem perm_R8 (hS : IsDefiningSU S) (hN : 0 < N) : (permData S hS).R8 := by
  have hd : (0 : ℝ) < d := by have := S.two_le; exact_mod_cast (show 0 < d by omega)
  refine ⟨1 / 2, 1 / ((d : ℝ) + 1), 1, by norm_num, by positivity, ?_⟩
  intro s hs
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  constructor
  · show |((s : ℝ) + 1) ^ 2 / 4 - (1 / 2) ^ 2 * (s : ℝ) ^ 2| ≤ 1 * (s : ℝ)
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith
  · rw [permData_γ hS hN]
    have h1 : (s : ℝ) * ((s : ℝ) + d) / ((d : ℝ) + 1) - 1 / ((d : ℝ) + 1) * (s : ℝ) ^ 2
        = (s : ℝ) * d / ((d : ℝ) + 1) := by field_simp; ring
    rw [h1, abs_of_nonneg (by positivity), one_mul, div_le_iff₀ (by positivity)]
    nlinarith

end Kpz.LaxFamily
