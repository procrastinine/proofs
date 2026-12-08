import Kpz.Rep.FixedVector
import Kpz.Rep.Decomposition
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Class-function matrix coefficients of unitary representations

Let `π` be a representation of a group `G` by unitary `ι × ι` matrices and `v` a vector whose
matrix coefficient `Ψ(g) = ⟨v, π(g) v⟩` is a class function.  Then
(`Kpz.Rep.class_expansion`)

`Ψ(g) = Σ_i (‖P_i v‖² / dim U_i) · χ_{U_i}(g)`,

for finitely many minimal invariant subspaces `U_i` with orthogonal projections `P_i` and
characters `χ_{U_i}(g) = tr(π(g) P_i)`.  This is the formula `Ψ = Σ_λ w_λ χ_λ / d_λ`,
`w_λ = ‖W_λ‖²`, of the proof of thm:mixture.

The manuscript averages `Ψ(h g h⁻¹)` over the Haar measure.  Here the average is replaced by a
fixed vector of the conjugation action on matrices with the Hilbert–Schmidt inner product
(`Kpz.Rep.exists_fixed_sub_mem_span`): from the rank-one matrix `T₀ = v v^*` it produces a matrix
`S` in the commutant of `π` which differs from `T₀` by an element of
`span{π(h) T₀ π(h)^* - T₀}`.  Such elements pair to zero with every `π(g)` (because `Ψ` is a class
function) and with every matrix of the commutant, so `tr(π(g) S) = Ψ(g)` and
`tr(P S) = ⟨v, P v⟩` for `P` in the commutant (`Kpz.Rep.exists_commutant_of_class`).  The
decomposition `Kpz.Rep.trace_mul_eq_sum` then gives the formula.

## Main definitions

* `Kpz.Rep.matRep π`: the representation on `EuclideanSpace ℂ ι` defined by matrices.
* `Kpz.Rep.hsVec`: the Hilbert–Schmidt identification of matrices with `EuclideanSpace ℂ (ι × ι)`.
-/

noncomputable section
open scoped InnerProductSpace
open Module Matrix WithLp

namespace Kpz.Rep

variable {G : Type*} [Group G] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Matrices acting on Euclidean space -/

/-- The representation on `EuclideanSpace ℂ ι` defined by a matrix representation. -/
def matRep (π : G →* Matrix ι ι ℂ) : Representation ℂ G (EuclideanSpace ℂ ι) where
  toFun g := Matrix.toEuclideanLin (π g)
  map_one' := by
    rw [map_one, ← coe_toEuclideanCLM_eq_toEuclideanLin, map_one]
    rfl
  map_mul' g h := by
    rw [map_mul, ← coe_toEuclideanCLM_eq_toEuclideanLin, map_mul]
    rfl

lemma matRep_apply (π : G →* Matrix ι ι ℂ) (g : G) (x : EuclideanSpace ℂ ι) :
    matRep π g x = toLp 2 (π g *ᵥ ofLp x) := rfl

lemma toEuclideanLin_mul (A B : Matrix ι ι ℂ) :
    Matrix.toEuclideanLin (A * B) = Matrix.toEuclideanLin A * Matrix.toEuclideanLin B := by
  rw [← coe_toEuclideanCLM_eq_toEuclideanLin, map_mul]
  rfl

lemma trace_toEuclideanLin (M : Matrix ι ι ℂ) :
    LinearMap.trace ℂ (EuclideanSpace ℂ ι) (Matrix.toEuclideanLin M) = M.trace := by
  rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.trace_eq_matrix_trace ℂ
    (EuclideanSpace.basisFun ι ℂ).toBasis, LinearMap.toMatrix_toLin]

omit [DecidableEq ι] in
lemma inner_euclidean (x y : EuclideanSpace ℂ ι) : ⟪x, y⟫_ℂ = star (ofLp x) ⬝ᵥ ofLp y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- A unitary matrix acts isometrically on Euclidean space. -/
lemma inner_unitary {U : Matrix ι ι ℂ} (hU : U * Uᴴ = 1) (x y : EuclideanSpace ℂ ι) :
    ⟪toLp 2 (U *ᵥ ofLp x), toLp 2 (U *ᵥ ofLp y)⟫_ℂ = ⟪x, y⟫_ℂ := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.1 hU
  rw [inner_euclidean, inner_euclidean, ofLp_toLp, ofLp_toLp, star_mulVec, ← dotProduct_mulVec,
    mulVec_mulVec, hU', one_mulVec]

lemma matRep_isometry (π : G →* Matrix ι ι ℂ) (hπ : ∀ g, π g * (π g)ᴴ = 1) (g : G)
    (x y : EuclideanSpace ℂ ι) : ⟪matRep π g x, matRep π g y⟫_ℂ = ⟪x, y⟫_ℂ :=
  inner_unitary (hπ g) x y

lemma map_inv_eq_conjTranspose (π : G →* Matrix ι ι ℂ) (hπ : ∀ g, π g * (π g)ᴴ = 1) (h : G) :
    π h⁻¹ = (π h)ᴴ := by
  have h1 : (π h)ᴴ * π h = 1 := mul_eq_one_comm.1 (hπ h)
  calc π h⁻¹ = ((π h)ᴴ * π h) * π h⁻¹ := by rw [h1, one_mul]
    _ = (π h)ᴴ * (π h * π h⁻¹) := by rw [mul_assoc]
    _ = (π h)ᴴ := by rw [← map_mul, mul_inv_cancel, map_one, mul_one]

/-! ### The Hilbert–Schmidt space -/

/-- The entries of a matrix, as a vector of `EuclideanSpace ℂ (ι × ι)`; the inner product is the
Hilbert–Schmidt pairing `tr(X^* Y)` (`inner_hsVec`). -/
def hsVec : Matrix ι ι ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (ι × ι) :=
  (Matrix.ofLinearEquiv ℂ).symm ≪≫ₗ (LinearEquiv.curry ℂ ℂ ι ι).symm ≪≫ₗ
    (WithLp.linearEquiv 2 ℂ (ι × ι → ℂ)).symm

omit [Fintype ι] [DecidableEq ι] in
lemma ofLp_hsVec (X : Matrix ι ι ℂ) (p : ι × ι) : ofLp (hsVec X) p = X p.1 p.2 := rfl

omit [DecidableEq ι] in
lemma inner_hsVec (X Y : Matrix ι ι ℂ) : ⟪hsVec X, hsVec Y⟫_ℂ = trace (Xᴴ * Y) := by
  rw [inner_euclidean]
  simp only [dotProduct, Pi.star_apply, ofLp_hsVec, Fintype.sum_prod_type, trace, diag_apply]
  exact Finset.sum_comm

/-- Conjugation `X ↦ U X U^*`, on the Hilbert–Schmidt space. -/
def adMap (U : Matrix ι ι ℂ) : Module.End ℂ (EuclideanSpace ℂ (ι × ι)) :=
  hsVec.toLinearMap ∘ₗ (LinearMap.mulLeft ℂ U ∘ₗ LinearMap.mulRight ℂ Uᴴ) ∘ₗ
    hsVec.symm.toLinearMap

lemma adMap_hsVec (U X : Matrix ι ι ℂ) : adMap U (hsVec X) = hsVec (U * X * Uᴴ) := by
  simp [adMap, mul_assoc]

/-- The conjugation action of a matrix representation on the Hilbert–Schmidt space. -/
def adRep (π : G →* Matrix ι ι ℂ) : G →* Module.End ℂ (EuclideanSpace ℂ (ι × ι)) where
  toFun g := adMap (π g)
  map_one' := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨X, rfl⟩ := hsVec.surjective x
    rw [map_one, adMap_hsVec, conjTranspose_one, one_mul, mul_one, one_apply_eq_self]
  map_mul' g h := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨X, rfl⟩ := hsVec.surjective x
    rw [mul_apply_eq_comp, map_mul, adMap_hsVec, adMap_hsVec, adMap_hsVec, conjTranspose_mul]
    simp only [mul_assoc]

lemma adRep_hsVec (π : G →* Matrix ι ι ℂ) (g : G) (X : Matrix ι ι ℂ) :
    adRep π g (hsVec X) = hsVec (π g * X * (π g)ᴴ) := adMap_hsVec _ _

lemma trace_conj_unitary {U : Matrix ι ι ℂ} (h1 : Uᴴ * U = 1) (X Y : Matrix ι ι ℂ) :
    trace ((U * X * Uᴴ)ᴴ * (U * Y * Uᴴ)) = trace (Xᴴ * Y) := by
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, h1, Matrix.one_mul, trace_mul_comm]
  simp only [Matrix.mul_assoc, h1, Matrix.mul_one]

lemma adRep_isometry (π : G →* Matrix ι ι ℂ) (hπ : ∀ g, π g * (π g)ᴴ = 1) (g : G)
    (x y : EuclideanSpace ℂ (ι × ι)) : ⟪adRep π g x, adRep π g y⟫_ℂ = ⟪x, y⟫_ℂ := by
  obtain ⟨X, rfl⟩ := hsVec.surjective x
  obtain ⟨Y, rfl⟩ := hsVec.surjective y
  rw [adRep_hsVec, adRep_hsVec, inner_hsVec, inner_hsVec]
  exact trace_conj_unitary (mul_eq_one_comm.1 (hπ g)) X Y

/-! ### From a class function to the commutant -/

omit [DecidableEq ι] in
lemma trace_mul_vecMulVec (M : Matrix ι ι ℂ) (v : ι → ℂ) :
    trace (M * vecMulVec v (star v)) = star v ⬝ᵥ (M *ᵥ v) := by
  simp only [trace, diag_apply, dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [vecMulVec, of_apply, Pi.star_apply]
  ring

/-- **The commutant operator attached to a class function** (replacing Haar averaging): if
`g ↦ ⟨v, π(g) v⟩` is a class function, there is a matrix `S` commuting with `π` with
`tr(π(g) S) = ⟨v, π(g) v⟩` for all `g` and `tr(P S) = ⟨v, P v⟩` for every `P` commuting with
`π`. -/
theorem exists_commutant_of_class (π : G →* Matrix ι ι ℂ) (hπ : ∀ g, π g * (π g)ᴴ = 1)
    (v : ι → ℂ) (hcl : ∀ g h, star v ⬝ᵥ (π (h * g * h⁻¹) *ᵥ v) = star v ⬝ᵥ (π g *ᵥ v)) :
    ∃ S : Matrix ι ι ℂ, (∀ h, S * π h = π h * S) ∧
      (∀ g, trace (π g * S) = star v ⬝ᵥ (π g *ᵥ v)) ∧
      ∀ P : Matrix ι ι ℂ, (∀ h, P * π h = π h * P) → trace (P * S) = star v ⬝ᵥ (P *ᵥ v) := by
  set T₀ := vecMulVec v (star v)
  obtain ⟨d, hd, hfix⟩ := exists_fixed_sub_mem_span (adRep π) (adRep_isometry π hπ) (hsVec T₀)
  set S := hsVec.symm (hsVec T₀ - d)
  have hS : hsVec S = hsVec T₀ - d := hsVec.apply_symm_apply _
  -- the linear functional `x ↦ tr(M X)` on the Hilbert–Schmidt space
  let ℓ : Matrix ι ι ℂ → (EuclideanSpace ℂ (ι × ι) →ₗ[ℂ] ℂ) := fun M =>
    (LinearMap.trace ℂ (ι → ℂ) ∘ₗ Matrix.toLinAlgEquiv'.toLinearMap ∘ₗ LinearMap.mulLeft ℂ M)
      ∘ₗ hsVec.symm.toLinearMap
  have hℓ : ∀ M X, ℓ M (hsVec X) = trace (M * X) := by
    intro M X
    simp only [ℓ, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.mulLeft_apply]
    exact Matrix.trace_toLin'_eq _
  have hgen : ∀ M, (∀ h, trace (M * (π h * T₀ * (π h)ᴴ)) = trace (M * T₀)) → ℓ M d = 0 := by
    intro M hM
    have hle : Submodule.span ℂ (Set.range fun h => adRep π h (hsVec T₀) - hsVec T₀) ≤
        LinearMap.ker (ℓ M) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨h, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, adRep_hsVec, hℓ, hℓ, hM, sub_self]
    exact hle hd
  have hcomm : ∀ M, trace (M * S) = trace (M * T₀) - ℓ M d := by
    intro M
    rw [← hℓ, hS, map_sub, hℓ]
  refine ⟨S, fun h => ?_, fun g => ?_, fun P hP => ?_⟩
  · have hfx := hfix h
    rw [← hS, adRep_hsVec] at hfx
    have e := hsVec.injective hfx
    have h1 : (π h)ᴴ * π h = 1 := mul_eq_one_comm.1 (hπ h)
    calc S * π h = π h * S * (π h)ᴴ * π h := by rw [e]
      _ = π h * S := by rw [mul_assoc, h1, mul_one]
  · rw [hcomm, hgen, sub_zero, trace_mul_vecMulVec]
    intro h
    have e1 := hcl g h⁻¹
    rw [inv_inv, map_mul, map_mul, map_inv_eq_conjTranspose π hπ] at e1
    rw [← trace_mul_vecMulVec, ← trace_mul_vecMulVec] at e1
    rw [← e1]
    calc trace (π g * (π h * T₀ * (π h)ᴴ)) = trace ((π g * π h * T₀) * (π h)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = trace ((π h)ᴴ * (π g * π h * T₀)) := trace_mul_comm _ _
      _ = trace ((π h)ᴴ * π g * π h * T₀) := by simp only [Matrix.mul_assoc]
  · rw [hcomm, hgen, sub_zero, trace_mul_vecMulVec]
    intro h
    have h1 : (π h)ᴴ * π h = 1 := mul_eq_one_comm.1 (hπ h)
    calc trace (P * (π h * T₀ * (π h)ᴴ)) = trace ((P * π h * T₀) * (π h)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = trace ((π h)ᴴ * (P * π h * T₀)) := trace_mul_comm _ _
      _ = trace ((π h)ᴴ * (P * π h) * T₀) := by simp only [Matrix.mul_assoc]
      _ = trace (P * T₀) := by rw [hP, ← Matrix.mul_assoc, h1, Matrix.one_mul]

/-! ### The expansion -/

/-- **Character expansion of a class-function matrix coefficient.**  For a representation `π` of
`G` by unitary matrices and a vector `v` such that `g ↦ ⟨v, π(g) v⟩` is a class function, there
are finitely many minimal invariant subspaces `U_i` (irreducible subrepresentations) with
`⟨v, π(g) v⟩ = Σ_i (‖P_{U_i} v‖² / dim U_i) · χ_{U_i}(g)` for all `g`, where
`χ_U(g) = tr(π(g) P_U)` (proof of thm:mixture). -/
theorem class_expansion (π : G →* Matrix ι ι ℂ) (hπ : ∀ g, π g * (π g)ᴴ = 1)
    (v : EuclideanSpace ℂ ι)
    (hcl : ∀ g h, ⟪v, matRep π (h * g * h⁻¹) v⟫_ℂ = ⟪v, matRep π g v⟫_ℂ) :
    ∃ (n : ℕ) (U : Fin n → Submodule ℂ (EuclideanSpace ℂ ι)),
      (∀ i, IsMinimalInvariant (matRep π) (U i)) ∧
      ∀ g, ⟪v, matRep π g v⟫_ℂ = ∑ i, ((‖(U i).starProjection v‖ ^ 2 / finrank ℂ (U i) : ℝ) : ℂ) *
        charOn (matRep π) (U i) g := by
  have hΨ : ∀ g, ⟪v, matRep π g v⟫_ℂ = star (ofLp v) ⬝ᵥ (π g *ᵥ ofLp v) := fun g => by
    rw [inner_euclidean, matRep_apply, ofLp_toLp]
  obtain ⟨S, hS, htr, hP⟩ := exists_commutant_of_class π hπ (ofLp v) (fun g h => by
    rw [← hΨ, ← hΨ, hcl])
  have hρ := matRep_isometry π hπ
  have hSc : ∀ g, Matrix.toEuclideanLin S * matRep π g = matRep π g * Matrix.toEuclideanLin S := by
    intro g
    change Matrix.toEuclideanLin S * Matrix.toEuclideanLin (π g) =
      Matrix.toEuclideanLin (π g) * Matrix.toEuclideanLin S
    rw [← toEuclideanLin_mul, ← toEuclideanLin_mul, hS]
  obtain ⟨n, U, hU, hsum⟩ := trace_mul_eq_sum hρ _ hSc ⊤ (fun _ _ _ => Submodule.mem_top)
  refine ⟨n, U, hU, fun g => ?_⟩
  have h1 := hsum g
  have htop : proj (⊤ : Submodule ℂ (EuclideanSpace ℂ ι)) = 1 := by
    rw [proj, Submodule.starProjection_top']
    rfl
  rw [htop, mul_one] at h1
  change LinearMap.trace ℂ _ (Matrix.toEuclideanLin (π g) * Matrix.toEuclideanLin S) = _ at h1
  rw [← toEuclideanLin_mul, trace_toEuclideanLin, htr, ← hΨ] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  -- the coefficient `tr(S P_i) = ⟨v, P_i v⟩ = ‖P_i v‖²`
  set Pm := Matrix.toEuclideanLin.symm (proj (U i))
  have hPm : Matrix.toEuclideanLin Pm = proj (U i) := LinearEquiv.apply_symm_apply _ _
  have hPc : ∀ h, Pm * π h = π h * Pm := by
    intro h
    apply Matrix.toEuclideanLin.injective
    rw [toEuclideanLin_mul, toEuclideanLin_mul, hPm]
    exact proj_comm hρ (hU i).invariant h
  have hcoef : LinearMap.trace ℂ _ (Matrix.toEuclideanLin S * proj (U i)) =
      ((‖(U i).starProjection v‖ ^ 2 : ℝ) : ℂ) := by
    rw [LinearMap.trace_mul_comm, ← hPm, ← toEuclideanLin_mul, trace_toEuclideanLin, hP Pm hPc]
    have e : star (ofLp v) ⬝ᵥ (Pm *ᵥ ofLp v) = ⟪v, (U i).starProjection v⟫_ℂ := by
      rw [inner_euclidean]
      congr 1
      change _ = ofLp (proj (U i) v)
      rw [← hPm]
      rfl
    rw [e, ← Submodule.inner_starProjection_left_eq_right]
    rw [show (U i).starProjection v = (U i).starProjection ((U i).starProjection v) from
      ((U i).starProjection_eq_self_iff.2 ((U i).starProjection_apply_mem v)).symm]
    rw [Submodule.inner_starProjection_left_eq_right, inner_self_eq_norm_sq_to_K]
    push_cast
    rw [(U i).starProjection_eq_self_iff.2 ((U i).starProjection_apply_mem v)]
    rfl
  rw [hcoef]
  push_cast
  rfl

end Kpz.Rep
