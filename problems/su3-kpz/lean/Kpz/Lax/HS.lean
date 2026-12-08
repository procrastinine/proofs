import Kpz.Lax.Degree
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Hilbert–Schmidt structure and the bound `0 ≤ 𝒞 ≤ c(D)` on `𝒟_D`

`hsEquiv : M_m(ℂ) ≃ ℓ²(m × m)` identifies matrices with the Hilbert–Schmidt inner product
`⟪M, N⟫ = Tr(M^* N)` (unnormalized; all bounds below are homogeneous).

* `trace_cas`: `𝒞` is self-adjoint for `Tr(M^* N)` when `G_ab^* = G_ba`;
* `cas_bounds`: for `Y ∈ 𝒟_D`, `0 ≤ ⟪Y, 𝒞Y⟫ ≤ c(D)‖Y‖²` and `‖𝒞Y‖ ≤ c(D)‖Y‖`
  (used in lem:create(a),(c); the manuscript derives it from ext:endsym and lem:degree).
-/

noncomputable section

set_option linter.unusedSimpArgs false

open Matrix Finset
open scoped InnerProductSpace

namespace Kpz.Lax

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The Hilbert–Schmidt identification `M_m(ℂ) ≅ ℓ²(m × m)`. -/
def hsEquiv : Matrix m m ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (m × m) where
  toFun M := (WithLp.equiv 2 (m × m → ℂ)).symm (fun p => M p.1 p.2)
  invFun v := Matrix.of (fun i j => (WithLp.equiv 2 _ v) (i, j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

lemma hsEquiv_apply (M : Matrix m m ℂ) (p : m × m) : hsEquiv M p = M p.1 p.2 := rfl

lemma inner_hsEquiv (M N : Matrix m m ℂ) : ⟪hsEquiv M, hsEquiv N⟫_ℂ = trace (Mᴴ * N) := by
  rw [PiLp.inner_apply]
  simp only [hsEquiv_apply, RCLike.inner_apply', trace, diag_apply, Matrix.mul_apply,
    conjTranspose_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rfl

lemma norm_hsEquiv_sq (M : Matrix m m ℂ) : ‖hsEquiv M‖ ^ 2 = (trace (Mᴴ * M)).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_hsEquiv]
  rfl

lemma trace_self_im (M : Matrix m m ℂ) : (trace (Mᴴ * M)).im = 0 := by
  rw [← inner_hsEquiv]
  exact inner_self_im (𝕜 := ℂ) _

lemma trace_self_nonneg (M : Matrix m m ℂ) : 0 ≤ (trace (Mᴴ * M)).re := by
  rw [← norm_hsEquiv_sq]; positivity

/-- `Tr(M^*[X,N]) = Tr([X^*,M]^* N)`. -/
lemma trace_ad (M N X : Matrix m m ℂ) :
    trace (Mᴴ * (X * N - N * X)) = trace ((Xᴴ * M - M * Xᴴ)ᴴ * N) := by
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_sub, Matrix.sub_mul, trace_sub, trace_sub, Matrix.mul_assoc]
  congr 1
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

/-- An abstract spectral bound: `x` has components only along eigenvectors of the symmetric
operator `T` with eigenvalues in `[0, c]`. -/
lemma spectral_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) {c : ℝ} (x : E)
    (hev : ∀ (μ : ℝ) (v : E), v ≠ 0 → T v = (μ : ℂ) • v → ⟪v, x⟫_ℂ ≠ 0 → 0 ≤ μ ∧ μ ≤ c) :
    0 ≤ RCLike.re ⟪x, T x⟫_ℂ ∧ RCLike.re ⟪x, T x⟫_ℂ ≤ c * ‖x‖ ^ 2
      ∧ ‖T x‖ ^ 2 ≤ c ^ 2 * ‖x‖ ^ 2 := by
  let b := hT.eigenvectorBasis rfl
  let μ := hT.eigenvalues rfl
  have hb : ∀ i, T (b i) = (μ i : ℂ) • b i := hT.apply_eigenvectorBasis rfl
  have hμ : ∀ i, ⟪b i, x⟫_ℂ ≠ 0 → 0 ≤ μ i ∧ μ i ≤ c :=
    fun i => hev (μ i) (b i) (b.orthonormal.ne_zero i) (hb i)
  have hTb : ∀ i, ⟪b i, T x⟫_ℂ = (μ i : ℂ) * ⟪b i, x⟫_ℂ := by
    intro i; rw [← hT (b i) x, hb i, inner_smul_left]; simp
  have hq : ⟪x, T x⟫_ℂ = ∑ i, (((μ i) * ‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← b.sum_inner_mul_inner x (T x)]
    apply Finset.sum_congr rfl; intro i _
    rw [hTb, ← inner_conj_symm x (b i)]
    push_cast
    rw [← Complex.conj_mul', starRingEnd_apply]
    simp only [Complex.star_def, Complex.conj_conj]
    ring
  have hre : RCLike.re ⟪x, T x⟫_ℂ = ∑ i, (μ i) * ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
    rw [hq, map_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [RCLike.re_to_complex, Complex.ofReal_re]
  have hn := b.sum_sq_norm_inner_right x
  have hnT := b.sum_sq_norm_inner_right (T x)
  refine ⟨?_, ?_, ?_⟩
  · rw [hre]
    apply Finset.sum_nonneg; intro i _
    by_cases h : ⟪b i, x⟫_ℂ = 0
    · simp [h]
    · exact mul_nonneg (hμ i h).1 (by positivity)
  · rw [hre, ← hn, Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    by_cases h : ⟪b i, x⟫_ℂ = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_right (hμ i h).2 (by positivity)
  · rw [← hnT, ← hn, Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    rw [hTb, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    by_cases h : ⟪b i, x⟫_ℂ = 0
    · simp [h]
    · apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (hμ i h).1 (hμ i h).2 2

namespace GlRel

variable {d s : ℕ} (L : GlRel (Matrix m m ℂ) d s)

/-- `𝒞` is self-adjoint for the Hilbert–Schmidt product when `G_ab^* = G_ba`. -/
lemma trace_cas (hg : ∀ a b, (L.g a b)ᴴ = L.g b a) (M N : Matrix m m ℂ) :
    trace (Mᴴ * L.cas N) = trace ((L.cas M)ᴴ * N) := by
  unfold cas
  rw [Matrix.mul_smul, trace_smul, conjTranspose_smul, Matrix.smul_mul, trace_smul]
  have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
  rw [h2]
  congr 1
  rw [Matrix.mul_sum, trace_sum, conjTranspose_sum, Matrix.sum_mul, trace_sum]
  apply Finset.sum_congr rfl; intro e _
  rw [Matrix.mul_sum, trace_sum, conjTranspose_sum, Matrix.sum_mul, trace_sum]
  apply Finset.sum_congr rfl; intro f _
  rw [trace_ad, hg, trace_ad, hg]

/-- `Tr(M^* 𝒞 M) = ½ Σ_{ef} ‖[G_fe, M]‖²`. -/
lemma trace_cas_self (hg : ∀ a b, (L.g a b)ᴴ = L.g b a) (M : Matrix m m ℂ) :
    trace (Mᴴ * L.cas M) = (2 : ℂ)⁻¹ * ∑ e, ∑ f,
      trace ((L.g f e * M - M * L.g f e)ᴴ * (L.g f e * M - M * L.g f e)) := by
  unfold cas
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
  congr 1
  rw [Matrix.mul_sum, trace_sum]
  apply Finset.sum_congr rfl; intro e _
  rw [Matrix.mul_sum, trace_sum]
  apply Finset.sum_congr rfl; intro f _
  rw [trace_ad, hg]

/-- Eigenvalues of `𝒞` on `𝒟_D` are among `c(0), …, c(D)`. -/
lemma eig_cD [NeZero d] : ∀ (D : ℕ) {Y : Matrix m m ℂ}, Y ∈ L.deg D → Y ≠ 0 →
    ∀ {μ : ℂ}, L.cas Y = μ • Y → ∃ k ≤ D, μ = (cD d k : ℂ) := by
  intro D
  induction D with
  | zero =>
    intro Y hY hY0 μ h
    rw [cas_deg_zero hY] at h
    refine ⟨0, le_rfl, ?_⟩
    have := (smul_eq_zero.mp h.symm).resolve_right hY0
    simp [this, cD]
  | succ D ih =>
    intro Y hY hY0 μ h
    have h1 := cas_deg_succ D hY
    rw [h, ← sub_smul] at h1
    by_cases hμ : μ = (cD d (D + 1) : ℂ)
    · exact ⟨D + 1, le_rfl, hμ⟩
    · have hYD : Y ∈ L.deg D := by
        have := Submodule.smul_mem _ (μ - (cD d (D + 1) : ℂ))⁻¹ h1
        rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hμ), one_smul] at this
      obtain ⟨k, hk, hk'⟩ := ih hYD hY0 h
      exact ⟨k, by omega, hk'⟩

lemma cD_mono {d k D : ℕ} (h : k ≤ D) : cD d k ≤ cD d D := by
  unfold cD
  exact Nat.mul_le_mul h (Nat.sub_le_sub_right (by omega) 1)

/-- `𝒞` on matrices, transported to `ℓ²`. -/
def casT : EuclideanSpace ℂ (m × m) →ₗ[ℂ] EuclideanSpace ℂ (m × m) := hsEquiv.conj L.casL

lemma casT_hs (M : Matrix m m ℂ) : L.casT (hsEquiv M) = hsEquiv (L.cas M) := by
  unfold casT
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  rfl

lemma casT_symm (hg : ∀ a b, (L.g a b)ᴴ = L.g b a) : L.casT.IsSymmetric := by
  intro x y
  obtain ⟨M, rfl⟩ := hsEquiv.surjective x
  obtain ⟨N, rfl⟩ := hsEquiv.surjective y
  rw [casT_hs, casT_hs, inner_hsEquiv, inner_hsEquiv, L.trace_cas hg]

/-- Components of `Y ∈ 𝒟_D` along eigenvectors of `𝒞` with eigenvalue `∉ {c(0),…,c(D)}`
vanish. -/
lemma inner_eig_zero [NeZero d] (hg : ∀ a b, (L.g a b)ᴴ = L.g b a) {v : EuclideanSpace ℂ (m × m)}
    {μ : ℝ} (hv : L.casT v = (μ : ℂ) • v) :
    ∀ (D : ℕ) {Y : Matrix m m ℂ}, Y ∈ L.deg D → (∀ k ≤ D, (μ : ℂ) ≠ (cD d k : ℂ)) →
      ⟪v, hsEquiv Y⟫_ℂ = 0 := by
  have key : ∀ Y : Matrix m m ℂ, ⟪v, hsEquiv (L.cas Y)⟫_ℂ = (μ : ℂ) * ⟪v, hsEquiv Y⟫_ℂ := by
    intro Y
    rw [← casT_hs, ← casT_symm L hg v, hv, inner_smul_left]
    simp
  intro D
  induction D with
  | zero =>
    intro Y hY hμ
    have h := key Y
    rw [cas_deg_zero hY, map_zero, inner_zero_right] at h
    have hμ0 : (μ : ℂ) ≠ 0 := by simpa [cD] using hμ 0 le_rfl
    exact (mul_eq_zero.mp h.symm).resolve_left hμ0
  | succ D ih =>
    intro Y hY hμ
    have h1 := ih (cas_deg_succ D hY) (fun k hk => hμ k (by omega))
    rw [map_sub, inner_sub_right, key, map_smul, inner_smul_right, ← sub_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr (hμ (D + 1) le_rfl))

/-- The bound `0 ≤ 𝒞 ≤ c(D)` on `𝒟_D`, and `‖𝒞Y‖ ≤ c(D)‖Y‖`. -/
theorem cas_bounds [NeZero d] (hg : ∀ a b, (L.g a b)ᴴ = L.g b a) (D : ℕ) {Y : Matrix m m ℂ}
    (hY : Y ∈ L.deg D) :
    0 ≤ (trace (Yᴴ * L.cas Y)).re
      ∧ (trace (Yᴴ * L.cas Y)).re ≤ (cD d D : ℝ) * (trace (Yᴴ * Y)).re
      ∧ (trace ((L.cas Y)ᴴ * L.cas Y)).re ≤ ((cD d D : ℝ)) ^ 2 * (trace (Yᴴ * Y)).re := by
  have hev : ∀ (μ : ℝ) (v : EuclideanSpace ℂ (m × m)), v ≠ 0 → L.casT v = (μ : ℂ) • v →
      ⟪v, hsEquiv Y⟫_ℂ ≠ 0 → 0 ≤ μ ∧ μ ≤ (cD d D : ℝ) := by
    intro μ v _ hTv hne
    have : ∃ k ≤ D, (μ : ℂ) = (cD d k : ℂ) := by
      by_contra hcon
      push_neg at hcon
      exact hne (inner_eig_zero L hg hTv D hY hcon)
    obtain ⟨k, hk, hμk⟩ := this
    have hμ : μ = (cD d k : ℝ) := by exact_mod_cast hμk
    refine ⟨by rw [hμ]; positivity, ?_⟩
    rw [hμ]; exact_mod_cast cD_mono hk
  obtain ⟨h1, h2, h3⟩ := spectral_bound (casT_symm L hg) (hsEquiv Y) hev
  rw [casT_hs, inner_hsEquiv, RCLike.re_to_complex] at h1
  rw [casT_hs, inner_hsEquiv, norm_hsEquiv_sq, RCLike.re_to_complex] at h2
  rw [casT_hs, norm_hsEquiv_sq, norm_hsEquiv_sq] at h3
  exact ⟨h1, h2, h3⟩

end GlRel

end Kpz.Lax
