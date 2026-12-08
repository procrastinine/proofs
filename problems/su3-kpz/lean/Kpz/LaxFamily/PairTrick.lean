import Kpz.LaxFamily.Group
import Kpz.Lax.Rect

/-!
# Averaging over a group orbit by a projection

The proofs of lem:coherent-channel and lem:adjoint-scalar average over a group orbit with the
Haar measure: the finite channel is the average of the compressions by the isometries
`V_ξ ψ = U(ξ ⊗ ψ)` over the coherent states `ξ`, and the ideal channel is the average of the
conjugations by the ideal gates. Here the average is replaced by the projection `conjProj`
onto the matrices fixed by a unitary representation of a group (`Kpz/LaxFamily/Group.lean`),
applied to a single vector that carries both the coherent state (through the weight `ξξ^*` of a
partial trace) and the ideal gate (through a linear map `B` with `B = Q^*YQ` on the orbit).
Since a convex continuous function that is bounded on the orbit is bounded at the projection,
the Cauchy–Schwarz estimate of the proof of lem:coherent-channel survives the averaging.

* `ptrW Z M`: the partial trace of `Z` over the auxiliary factor against the weight `M`;
  `ptrW_coh`: `ptrW Z (ξξ^*) = K_ξ^* Z K_ξ` with `K_ξ ψ = ξ ⊗ ψ`;
  `ptrW_one`: `ptrW Z (|A|⁻¹ 1) = τ_A Z`.
* `pair_trick`: if on the orbit of `v` the weight is `ξξ^*` and the ideal part is `Q^*YQ` with
  `Q` unitary and `‖U(ξ ⊗ ψ) - ξ ⊗ Qψ‖ ≤ δ‖ψ‖`, while at the projection the weight is `|A|⁻¹ 1`
  and the ideal part is `cY`, then `‖τ_A(U^*(1 ⊗ Y)U) - cY‖ ≤ 2δ‖Y‖`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset Kpz.CurrentBound Kpz.Lax
open scoped Kronecker

namespace Kpz.LaxFamily

variable {α W : Type*} [Fintype α] [DecidableEq α] [Fintype W] [DecidableEq W]

/-! ### Partial traces against a weight -/

/-- The partial trace over the auxiliary factor against a weight `M`:
`(ptrW Z M)_{ww'} = Σ_{a,a'} M_{a'a} Z_{(a,w),(a',w')}`. -/
def ptrW (Z : Matrix (α × W) (α × W) ℂ) : Matrix α α ℂ →ₗ[ℂ] Matrix W W ℂ where
  toFun M := Matrix.of fun w w' => ∑ a, ∑ a', M a' a * Z (a, w) (a', w')
  map_add' M M' := by
    ext w w'; simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, Matrix.of_apply]
  map_smul' c M := by
    ext w w'
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, RingHom.id_apply, Finset.mul_sum,
      mul_assoc]

lemma ptrW_apply (Z : Matrix (α × W) (α × W) ℂ) (M : Matrix α α ℂ) (w w' : W) :
    ptrW Z M w w' = ∑ a, ∑ a', M a' a * Z (a, w) (a', w') := rfl

/-- `ptrW Z (ξξ^*) = K_ξ^* Z K_ξ`. -/
lemma ptrW_coh (Z : Matrix (α × W) (α × W) ℂ) (ξ : α → ℂ) :
    ptrW Z (vecMulVec ξ (star ξ)) = (Kz ξ)ᴴ * Z * Kz ξ := by
  ext w w'
  rw [ptrW_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, Kz, vecMulVec_apply,
    Pi.star_apply, apply_ite star, star_zero, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  ring

/-- `ptrW Z (|A|⁻¹ 1) = τ_A Z`. -/
lemma ptrW_one (Z : Matrix (α × W) (α × W) ℂ) :
    ptrW Z ((Fintype.card α : ℂ)⁻¹ • (1 : Matrix α α ℂ)) = ptrA Z := by
  ext w w'
  simp only [ptrW_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ptrA, Finset.mul_sum]

/-- `Tr(τ_A(U^*(1 ⊗ M)U)) = Tr M`. -/
lemma trace_ptrA_conj_site [Nonempty α] {U : Matrix (α × W) (α × W) ℂ} (hU : U * Uᴴ = 1)
    (M : Matrix W W ℂ) : trace (ptrA (Uᴴ * siteHom α W M * U)) = trace M := by
  rw [trace_ptrA, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hU, Matrix.mul_one,
    siteHom_apply, trace_kronecker, trace_one, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]

/-- `K_ξ^* (1 ⊗ Y) K_ξ = Y` for a unit vector `ξ`. -/
lemma Kz_site_Kz {ξ : α → ℂ} (hξ : star ξ ⬝ᵥ ξ = 1) (Y : Matrix W W ℂ) :
    (Kz ξ)ᴴ * siteHom α W Y * Kz ξ = Y := by
  rw [Matrix.mul_assoc, siteHom_mul_Kz, ← Matrix.mul_assoc, Kz_conj_mul, hξ, one_smul,
    Matrix.one_mul]

lemma hr_mul_unitary_right {Q : Matrix W W ℂ} (hQ : Q * Qᴴ = 1) (Y : Matrix W W ℂ) :
    hr (Y * Q) = hr Y := by
  rw [← hr_conjTranspose, conjTranspose_mul,
    hr_mul_isometry (by rw [conjTranspose_conjTranspose]; exact hQ), hr_conjTranspose]

/-- `ab ≤ t a²/2 + b²/(2t)`. -/
lemma mul_le_amgm {a b t : ℝ} (ht : 0 < t) : a * b ≤ t * a ^ 2 / 2 + b ^ 2 / (2 * t) := by
  have h : 0 ≤ (t * a - b) ^ 2 := sq_nonneg _
  have e : t * a ^ 2 / 2 + b ^ 2 / (2 * t) - a * b = (t * a - b) ^ 2 / (2 * t) := by
    field_simp; ring
  have : 0 ≤ (t * a - b) ^ 2 / (2 * t) := div_nonneg h (by positivity)
  linarith

/-! ### The comparison on a group orbit -/

/-- **The averaged comparison** (proofs of lem:coherent-channel and lem:adjoint-scalar): on the
orbit of `v` under `X ↦ π(g)Xπ(g)^*` the weight `a(X)` is a coherent state `ξξ^*` and the ideal
part `B(X)` is `Q^*YQ`, with `‖U(ξ ⊗ ψ) - ξ ⊗ Qψ‖ ≤ δ‖ψ‖`; at the projection of `v` onto the fixed
matrices the weight is `|A|⁻¹ 1` and the ideal part is `cY`. Then
`‖τ_A(U^*(1 ⊗ Y)U) - cY‖ ≤ 2δ‖Y‖`. -/
theorem pair_trick [Nonempty α] {κ : Type*} [Fintype κ] [DecidableEq κ] {G : Type*} [Group G]
    (π : G →* Matrix κ κ ℂ) (hπ : ∀ g, π g * (π g)ᴴ = 1) (v : Matrix κ κ ℂ)
    (a : Matrix κ κ ℂ →ₗ[ℂ] Matrix α α ℂ) (B : Matrix κ κ ℂ →ₗ[ℂ] Matrix W W ℂ)
    {U : Matrix (α × W) (α × W) ℂ} (hU : U * Uᴴ = 1) (Y : Matrix W W ℂ) (c : ℂ) {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hP1 : a (conjProj π v) = (Fintype.card α : ℂ)⁻¹ • (1 : Matrix α α ℂ))
    (hP2 : B (conjProj π v) = c • Y)
    (horb : ∀ g, ∃ ξ : α → ℂ, ∃ Q : Matrix W W ℂ, star ξ ⬝ᵥ ξ = 1 ∧ Q * Qᴴ = 1 ∧
      a (π g * v * (π g)ᴴ) = vecMulVec ξ (star ξ) ∧ B (π g * v * (π g)ᴴ) = Qᴴ * Y * Q ∧
      ∀ ψ, vn ((U * Kz ξ - Kz ξ * Q) *ᵥ ψ) ≤ δ * vn ψ) :
    hn (ptrA (Uᴴ * siteHom α W Y * U) - c • Y) ≤ 2 * δ * hn Y := by
  set Z := Uᴴ * siteHom α W Y * U with hZ
  set Z2 := Uᴴ * siteHom α W (Yᴴ * Y) * U with hZ2
  set D := ptrA Z - c • Y with hD
  -- the bound for one test matrix `F` and one `t > 0`
  have key : ∀ (F : Matrix W W ℂ) (t : ℝ), 0 < t →
      ‖trace (Fᴴ * D)‖ ≤ δ * t * hn F ^ 2 / 2 + δ * hn F * hn Y + δ / (2 * t) * hn Y ^ 2 := by
    intro F t ht
    let ℓ : Matrix κ κ ℂ →ₗ[ℂ] ℂ :=
      Matrix.traceLinearMap W ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ Fᴴ ∘ₗ (ptrW Z ∘ₗ a - B)
    let m : Matrix κ κ ℂ →ₗ[ℝ] ℝ :=
      Complex.reLm ∘ₗ (Matrix.traceLinearMap W ℂ ℂ ∘ₗ ptrW Z2 ∘ₗ a).restrictScalars ℝ
    have hℓ : ∀ X, ℓ X = trace (Fᴴ * (ptrW Z (a X) - B X)) := fun X => rfl
    have hm : ∀ X, m X = (trace (ptrW Z2 (a X))).re := fun X => rfl
    let f : Matrix κ κ ℂ → ℝ := fun X => ‖ℓ X‖ - δ / (2 * t) * m X
    have hconv : ConvexOn ℝ Set.univ f := by
      refine ⟨convex_univ, fun x _ y _ p q hp hq _ => ?_⟩
      have h1 : ℓ (p • x + q • y) = p • ℓ x + q • ℓ y := by
        rw [map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
      have h2 : m (p • x + q • y) = p * m x + q * m y := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      show ‖ℓ (p • x + q • y)‖ - δ / (2 * t) * m (p • x + q • y)
        ≤ p • (‖ℓ x‖ - δ / (2 * t) * m x) + q • (‖ℓ y‖ - δ / (2 * t) * m y)
      rw [h1, h2, smul_eq_mul, smul_eq_mul]
      have := norm_add_le (p • ℓ x) (q • ℓ y)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hp, Real.norm_of_nonneg hq] at this
      nlinarith
    have hcont : Continuous f :=
      (continuous_norm.comp (ℓ.continuous_of_finiteDimensional)).sub
        (continuous_const.mul (m.continuous_of_finiteDimensional))
    have horb' : ∀ g, f (π g * v * (π g)ᴴ) ≤ δ * t * hn F ^ 2 / 2 + δ * hn F * hn Y := by
      intro g
      obtain ⟨ξ, Q, hξ, hQ, ha, hB, hbd⟩ := horb g
      set V := U * Kz ξ with hV
      set W' := Kz ξ * Q with hW'
      have e1 : ptrW Z (a (π g * v * (π g)ᴴ)) = Vᴴ * siteHom α W Y * V := by
        rw [ha, ptrW_coh, hZ, hV, conjTranspose_mul]; simp only [Matrix.mul_assoc]
      have e2 : B (π g * v * (π g)ᴴ) = W'ᴴ * siteHom α W Y * W' := by
        have : W'ᴴ * siteHom α W Y * W' = Qᴴ * ((Kz ξ)ᴴ * siteHom α W Y * Kz ξ) * Q := by
          rw [hW', conjTranspose_mul]; simp only [Matrix.mul_assoc]
        rw [this, Kz_site_Kz hξ, hB]
      have e3 : m (π g * v * (π g)ᴴ) = hr (siteHom α W Y * V) ^ 2 := by
        rw [hm, ha, ptrW_coh, hr_sq, hZ2, conjTranspose_mul, conjTranspose_siteHom, hV,
          conjTranspose_mul, map_mul]
        congr 2; simp only [Matrix.mul_assoc]
      have e4 : hr ((siteHom α W Y)ᴴ * W') = hn Y := by
        rw [conjTranspose_siteHom, hW', ← Matrix.mul_assoc, siteHom_mul_Kz, Matrix.mul_assoc]
        have h := hr_Kz_mul ξ (Yᴴ * Q)
        rw [hr_mul_unitary_right hQ, hr_conjTranspose, vn_sq_dot, hξ, Complex.one_re, one_mul,
          hr_eq_hn] at h
        exact (pow_left_inj₀ (hr_nonneg _) (hn_nonneg _) two_ne_zero).mp h
      have hD' : ∀ ψ, vn ((V - W') *ᵥ ψ) ≤ δ * vn ψ := hbd
      have hb := trace_diff_bound V W' (siteHom α W Y) F hδ hD'
      rw [e4] at hb
      have hl : ℓ (π g * v * (π g)ᴴ)
          = trace (Fᴴ * (Vᴴ * siteHom α W Y * V - W'ᴴ * siteHom α W Y * W')) := by
        rw [hℓ, e1, e2]
      have hamgm := mul_le_amgm (a := hn F) (b := hr (siteHom α W Y * V)) ht
      show ‖ℓ (π g * v * (π g)ᴴ)‖ - δ / (2 * t) * m (π g * v * (π g)ᴴ) ≤ _
      rw [hl, e3]
      have hδ2 : δ / (2 * t) * hr (siteHom α W Y * V) ^ 2
          = δ * (hr (siteHom α W Y * V) ^ 2 / (2 * t)) := by ring
      rw [hδ2]
      nlinarith [mul_le_mul_of_nonneg_left hamgm hδ]
    have hP := conjProj_le π hπ hconv hcont horb'
    have hℓP : ℓ (conjProj π v) = trace (Fᴴ * D) := by
      rw [hℓ, hP1, hP2, ptrW_one]
    have hmP : m (conjProj π v) = hn Y ^ 2 := by
      rw [hm, hP1, ptrW_one, hZ2, trace_ptrA_conj_site hU, hn_sq]
    show ‖trace (Fᴴ * D)‖ ≤ _
    have : f (conjProj π v) = ‖trace (Fᴴ * D)‖ - δ / (2 * t) * hn Y ^ 2 := by
      show ‖ℓ (conjProj π v)‖ - δ / (2 * t) * m (conjProj π v) = _
      rw [hℓP, hmP]
    linarith
  -- choose `F = D` and `t = ‖Y‖/‖D‖`
  by_cases hY : hn Y = 0
  · have hY0 : Y = 0 := hn_eq_zero hY
    have : D = 0 := by
      rw [hD, hZ, hY0, map_zero, Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_zero]
      ext w w'; simp [ptrA]
    rw [this, hY]; simp [hn]
  by_cases hD0 : hn D = 0
  · rw [hD0]; have := hn_nonneg Y; positivity
  have hYp : 0 < hn Y := lt_of_le_of_ne (hn_nonneg Y) (Ne.symm hY)
  have hDp : 0 < hn D := lt_of_le_of_ne (hn_nonneg D) (Ne.symm hD0)
  have hk := key D (hn Y / hn D) (div_pos hYp hDp)
  have hDD : hn D ^ 2 ≤ ‖trace (Dᴴ * D)‖ := by
    rw [hn_sq]; exact Complex.re_le_norm _
  have e : δ * (hn Y / hn D) * hn D ^ 2 / 2 + δ * hn D * hn Y
      + δ / (2 * (hn Y / hn D)) * hn Y ^ 2 = 2 * δ * hn Y * hn D := by
    field_simp; ring
  rw [e] at hk
  have h2 : hn D * hn D ≤ 2 * δ * hn Y * hn D := by nlinarith
  exact le_of_mul_le_mul_right (by linarith) hDp

end Kpz.LaxFamily
