import Kpz.Mixture.ConjRational
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Classification
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Laurent
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant

/-!
# The irreducible constituents of the conjugation representation

Proof of thm:mixture.  Let `U` be a minimal nonzero subspace invariant
under `π(u) = u_A ⊗ \bar u_A`, `u ∈ U(d)`.

* `U` is invariant under `GL(d, ℂ)` acting by `X ↦ g_A X g_A^{-1}` (the unitary trick), and it
  carries an irreducible rational representation of `GL(d, ℂ)` (`glSub`, `isRationalRep_glSub`,
  `isIrreducible_glSub`).
* By the highest-weight classification this representation is a rational Weyl module `V_l`, whose
  character at `diag(t)` is `(t_1 ⋯ t_d)^{l_d} s_μ(t)`, with `s_μ` the Schur polynomial of the
  Young diagram `μ` of `l - l_d`, which has at most `d - 1` rows (TauCeti).
* The scalar matrices act trivially on operators, so `(c^d)^{l_d} c^{|μ|} = 1` for every `c ≠ 0`,
  hence `|μ| = -d l_d` and `d ∣ |μ|`.
* On a diagonal unitary `u = diag(z)` with `z_1 ⋯ z_d = 1` the character of `U` is
  `s_μ(z) = det(z_i^{λ_j + d - j}) / det(z_i^{d - j})`, `λ_j` the row lengths of `μ` (Jacobi's
  bialternant formula, in the division-free form used here).

The result is `exists_label`: Weyl's character formula for the constituents `U`, with labels
`λ_1 ≥ … ≥ λ_d = 0`, `d ∣ |λ|`.
-/

noncomputable section
open Matrix Finset
open scoped Kronecker InnerProductSpace
namespace Kpz.Mixture
open Kpz.Lax Kpz.Experiment Kpz.Rep WithLp

variable {d L : ℕ}

/-- A subspace invariant under the unitary group, as a subrepresentation of `X ↦ g_A X g_A^{-1}`
of `GL(d, ℂ)` (unitary trick, `TauCeti.IsRationalRep.apply_mem_of_forall_unitary`). -/
def glSub (A : Finset (Fin L)) {U : Submodule ℂ (EuclideanSpace ℂ (Cfg d L × Cfg d L))}
    (hU : IsInvariant (matRep (unitaryConj A)) U) : Subrepresentation (glRep (d := d) A) where
  toSubmodule := U
  apply_mem_toSubmodule g _ hv :=
    (isRationalRep_glRep A).apply_mem_of_forall_unitary (fun u w hw => hU u w hw) g hv

/-- The subrepresentation `glSub` is rational: its matrix coefficients are matrix coefficients of
the conjugation representation. -/
lemma isRationalRep_glSub (A : Finset (Fin L))
    {U : Submodule ℂ (EuclideanSpace ℂ (Cfg d L × Cfg d L))}
    (hU : IsInvariant (matRep (unitaryConj A)) U) :
    TauCeti.IsRationalRep (glSub A hU).toRepresentation := by
  rw [TauCeti.isRationalRep_iff_forall_dual_apply_mem_rationalFunctions]
  intro f w
  obtain ⟨f', hf'⟩ := LinearMap.exists_extend f
  have e : (fun g => f ((glSub A hU).toRepresentation g w)) =
      fun g => f' (glRep A g (w : EuclideanSpace ℂ (Cfg d L × Cfg d L))) := by
    funext g
    rw [← hf']
    rfl
  rw [e]
  exact (isRationalRep_glRep A).dual_apply_mem_rationalFunctions f' _

/-- On a minimal invariant subspace, `glSub` is irreducible. -/
lemma isIrreducible_glSub (A : Finset (Fin L))
    {U : Submodule ℂ (EuclideanSpace ℂ (Cfg d L × Cfg d L))}
    (hU : IsMinimalInvariant (matRep (unitaryConj A)) U) :
    (glSub A hU.invariant).toRepresentation.IsIrreducible := by
  have : Nontrivial (glSub A hU.invariant).toSubmodule :=
    Submodule.nontrivial_iff_ne_bot.2 hU.ne_bot
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩,
           eq_bot_or_eq_top := fun T => ?_ }
  have hV : IsInvariant (matRep (unitaryConj A))
      (T.toSubmodule.map (glSub A hU.invariant).toSubmodule.subtype) := by
    rintro u _ ⟨y, hy, rfl⟩
    exact ⟨_, T.apply_mem_toSubmodule (Unitary.toUnits u) hy, rfl⟩
  rcases hU.minimal _ hV (Submodule.map_subtype_le _ _) with h | h
  · left
    apply Subrepresentation.ext
    show T.toSubmodule = ⊥
    apply Submodule.map_injective_of_injective (glSub A hU.invariant).toSubmodule.injective_subtype
    rw [h, Submodule.map_bot]
  · right
    apply Subrepresentation.ext
    show T.toSubmodule = ⊤
    rw [eq_top_iff]
    intro y _
    have hy : (y : EuclideanSpace ℂ (Cfg d L × Cfg d L)) ∈
        T.toSubmodule.map (glSub A hU.invariant).toSubmodule.subtype := by
      rw [h]
      exact y.2
    obtain ⟨z, hz, hzy⟩ := hy
    rwa [Subtype.ext hzy] at hz

/-- The character of `π` on an invariant subspace is the character of `glSub` at the same unitary
matrix. -/
lemma charOn_eq_character (A : Finset (Fin L))
    {U : Submodule ℂ (EuclideanSpace ℂ (Cfg d L × Cfg d L))}
    (hU : IsInvariant (matRep (unitaryConj A)) U) (u : Matrix.unitaryGroup (Fin d) ℂ) :
    charOn (matRep (unitaryConj A)) U u =
      (glSub A hU).toRepresentation.character (Unitary.toUnits u) := by
  rw [charOn_eq_trace_restrict _ hU]
  rfl

/-! ### Scalars act trivially -/

lemma glConj_scalar (A : Finset (Fin L)) (c : ℂˣ) :
    glConj A (TauCeti.diagGL fun _ : Fin d => c) = 1 := by
  have h1 : ((TauCeti.diagGL fun _ : Fin d => c : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) =
      diagonal fun _ => (c : ℂ) := TauCeti.diagGL_coe _
  have h2 : (((TauCeti.diagGL fun _ : Fin d => c)⁻¹ : GL (Fin d) ℂ) :
      Matrix (Fin d) (Fin d) ℂ) = diagonal fun _ => ((c⁻¹ : ℂˣ) : ℂ) := by
    rw [← map_inv, TauCeti.diagGL_coe]
    rfl
  rw [glConj, h1, h2, tpS_diagonal, tpS_diagonal, diagonal_transpose, diagonal_kronecker_diagonal,
    ← diagonal_one]
  congr 1
  funext p
  simp only [prod_const]
  rw [← mul_pow, Units.mul_inv, one_pow]

lemma glSub_scalar (A : Finset (Fin L)) {U : Submodule ℂ (EuclideanSpace ℂ (Cfg d L × Cfg d L))}
    (hU : IsInvariant (matRep (unitaryConj A)) U) (c : ℂˣ) :
    (glSub A hU).toRepresentation (TauCeti.diagGL fun _ => c) = 1 := by
  refine LinearMap.ext fun y => Subtype.ext ?_
  change toLp 2 (glConj A (TauCeti.diagGL fun _ => c) *ᵥ
    ofLp (y : EuclideanSpace ℂ (Cfg d L × Cfg d L))) = y
  rw [glConj_scalar, one_mulVec, toLp_ofLp]

lemma character_glSub_scalar (A : Finset (Fin L))
    {U : Submodule ℂ (EuclideanSpace ℂ (Cfg d L × Cfg d L))}
    (hU : IsInvariant (matRep (unitaryConj A)) U) (c : ℂˣ) :
    (glSub A hU).toRepresentation.character (TauCeti.diagGL fun _ => c) = Module.finrank ℂ U := by
  rw [Representation.character, glSub_scalar, LinearMap.trace_one]
  rfl

/-! ### The labels -/

/-- The evaluation of TauCeti's alternant polynomial `det(X_i^{α_j})` at a point. -/
lemma eval_alternant_poly (z : Fin d → ℂ) (α : Fin d → ℕ) :
    MvPolynomial.eval z (TauCeti.alternant (Fin d) ℂ α) = det (Matrix.of fun i j => z i ^ α j) := by
  rw [TauCeti.alternant, RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply]

/-- `(2^d)^k 2^m = 1` with `k ∈ ℤ`, `m ∈ ℕ` forces `m = -d k`. -/
lemma eq_neg_mul_of_two_pow (k : ℤ) (m : ℕ)
    (h : ((((Units.mk0 (2 : ℂ) two_ne_zero) ^ d) ^ k : ℂˣ) : ℂ) * (2 : ℂ) ^ m = 1) :
    (m : ℤ) = d * (-k) := by
  rw [Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, Units.val_mk0, ← zpow_natCast,
    ← _root_.zpow_mul, ← zpow_natCast, ← zpow_add₀ two_ne_zero] at h
  have h' : ((2 : ℝ) ^ ((d : ℤ) * k + m) : ℝ) = 1 := by
    have e : (((2 : ℝ) ^ ((d : ℤ) * k + m) : ℝ) : ℂ) = (2 : ℂ) ^ ((d : ℤ) * k + m) := by
      rw [Complex.ofReal_zpow]
      norm_num
    exact_mod_cast e.trans h
  rw [zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)] at h'
  linarith

/-- **Weyl's character formula for the constituents** (proof of thm:mixture).  On a minimal
invariant subspace `U` of `π(u) = u_A ⊗ \bar u_A`, there is a label `λ_1 ≥ … ≥ λ_d = 0` with
`d ∣ |λ|` such that the character of `U` at every diagonal unitary `diag(z)` with
`z_1 ⋯ z_d = 1` satisfies `χ_U(diag z) det(z_i^{d-j}) = det(z_i^{λ_j + d - j})`. -/
theorem exists_label (A : Finset (Fin L)) {U : Submodule ℂ (EuclideanSpace ℂ (Cfg d L × Cfg d L))}
    (hU : IsMinimalInvariant (matRep (unitaryConj A)) U) :
    ∃ lam : Fin d → ℕ, IsLabel lam ∧ d ∣ ∑ i, lam i ∧
      ∀ (u : Matrix.unitaryGroup (Fin d) ℂ) (z : Fin d → ℂ),
        (u : Matrix (Fin d) (Fin d) ℂ) = diagonal z → ∏ i, z i = 1 →
          charOn (matRep (unitaryConj A)) U u * alternant 0 z = alternant lam z := by
  have := isIrreducible_glSub A hU
  obtain ⟨l, ⟨e⟩⟩ := (isRationalRep_glSub A hU.invariant).exists_nonempty_equiv_rationalWeylRep
  have hchar : ∀ t : Fin d → ℂˣ,
      (glSub A hU.invariant).toRepresentation.character (TauCeti.diagGL t) =
        (((∏ i, t i) ^ l.detShift : ℂˣ) : ℂ) *
          MvPolynomial.eval (fun i => (t i : ℂ))
            (TauCeti.diagramSchurPoly d ℂ l.detShiftShape) := by
    intro t
    rw [Representation.char_iso
      (W := (TauCeti.weylModuleOfShape ℂ d l.detShiftShape).toSubmodule) e]
    exact TauCeti.char_rationalWeylRep_diagonal_eq_eval_diagramSchurPoly ℂ d l t
  set μ := l.detShiftShape with hμ
  have hμd : μ.colLen 0 ≤ d - 1 := l.colLen_zero_detShiftShape_le_pred
  refine ⟨fun j => μ.rowLen j, ⟨fun i j hij => μ.rowLen_anti _ _ hij, fun i hi => ?_⟩, ?_, ?_⟩
  · exact YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
  · -- the scalars act trivially: `(c^d)^{l_d} c^{|μ|} = 1`
    have hfin : (Module.finrank ℂ U : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 fun h0 => hU.ne_bot (Submodule.finrank_eq_zero.1 h0)
    have hc : ∀ c : ℂˣ, (Module.finrank ℂ U : ℂ) = (((c ^ d) ^ l.detShift : ℂˣ) : ℂ) *
        ((c : ℂ) ^ μ.card *
          MvPolynomial.eval (fun _ => (1 : ℂ)) (TauCeti.diagramSchurPoly d ℂ μ)) := by
      intro c
      have h := hchar (fun _ => c)
      rw [character_glSub_scalar, prod_const, card_univ, Fintype.card_fin] at h
      rw [h]
      congr 1
      have hsm : (fun _ : Fin d => (c : ℂ)) = (c : ℂ) • fun _ => (1 : ℂ) := by
        funext i
        simp
      rw [hsm, TauCeti.isHomogeneous_diagramSchurPoly.eval_smul]
    have h1 := hc 1
    simp only [one_pow, _root_.one_zpow, Units.val_one, one_mul] at h1
    have h2 := hc (Units.mk0 2 two_ne_zero)
    rw [← h1, Units.val_mk0] at h2
    have h3 : ((((Units.mk0 (2 : ℂ) two_ne_zero) ^ d) ^ l.detShift : ℂˣ) : ℂ) * (2 : ℂ) ^ μ.card *
        Module.finrank ℂ U = 1 * Module.finrank ℂ U := by
      rw [one_mul, mul_assoc]
      exact h2.symm
    have h4 := eq_neg_mul_of_two_pow _ _ (mul_right_cancel₀ hfin h3)
    have hdvd : d ∣ μ.card := Int.natCast_dvd_natCast.1 ⟨_, h4⟩
    rw [Fin.sum_univ_eq_sum_range (fun j => μ.rowLen j) d,
      ← YoungDiagram.card_eq_sum_range_rowLen μ (by omega)]
    exact hdvd
  · intro u z hu hz
    have hz0 : ∀ i, z i ≠ 0 := by
      intro i h0
      have hu' := Matrix.mem_unitaryGroup_iff.1 u.2
      rw [hu] at hu'
      have := congrFun (congrFun hu' i) i
      simp [Matrix.star_eq_conjTranspose, diagonal_conjTranspose, h0] at this
    let t : Fin d → ℂˣ := fun i => Units.mk0 (z i) (hz0 i)
    have hut : Unitary.toUnits u = TauCeti.diagGL t := by
      ext1
      rw [TauCeti.diagGL_coe]
      change (u : Matrix (Fin d) (Fin d) ℂ) = _
      rw [hu]
      rfl
    have hprod : ∏ i, t i = 1 := Units.ext (by rw [Units.coe_prod]; exact hz)
    rw [charOn_eq_character A hU.invariant, hut, hchar, hprod, _root_.one_zpow, Units.val_one,
      one_mul]
    have ht : (fun i => (t i : ℂ)) = z := funext fun i => rfl
    rw [ht]
    have hb := congrArg (MvPolynomial.eval z)
      (TauCeti.diagramSchurPoly_mul_alternant (R := ℂ) d μ (by omega))
    rw [map_mul, eval_alternant_poly, eval_alternant_poly] at hb
    have h0 : alternant 0 z = det (Matrix.of fun i (j : Fin d) => z i ^ (d - 1 - (j : ℕ))) := by
      simp [alternant, shifted]
    rw [h0, hb]
    rfl

end Kpz.Mixture
