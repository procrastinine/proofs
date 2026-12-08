import Kpz.LaxFamily.Basic

/-!
# General one-site formulas and the current (lem:lf-onesite, lem:lf-current)

Proofs of `LfOnesite`, `LfOnesiteIII` (lem:lf-onesite) and `LfCurrent`
(lem:lf-current) of `Kpz.LaxFamily.Defs`.

The one-site formulas follow the proof of lem:lf-onesite: with `Z² = W_s`,
`(u - iZ) N (u + iZ) = (u² + W_s) N + iu[N, Z] - ½[Z,[Z,N]]`, the site trace of `Z` is the scalar
`c` (the `D^b` are traceless), and the site trace of `[X,[X, M ⊗ 1]]` is `c_V 𝒞M`.
Item (iii) multiplies (R2) by `L_1^*` and `L_0^*` as in the proof of lem:lf-onesite.

For lem:lf-current, `ι > 0` is proved as in the proof of lem:lf-current: if `[h, 1 ⊗ q] = 0`, the set of
`v ∈ i𝔤` with `[h, 1 ⊗ π_V(v)] = 0` is an `ad`-invariant subspace containing `y ≠ 0`, hence
everything by simplicity; then each `D^b`-block of `h` is a scalar by irreducibility, so
`h ∈ M_n ⊗ 1`, and invariance makes `h` a scalar.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset
open scoped Kronecker

namespace Kpz.LaxFamily

/-! ### Kronecker products and partial traces -/

section KronHelpers

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma sum_kron {β : Type*} (t : Finset β) (M : β → Matrix ι ι ℂ) (P : Matrix κ κ ℂ) :
    (∑ b ∈ t, M b) ⊗ₖ P = ∑ b ∈ t, M b ⊗ₖ P := by
  ext ⟨a, x⟩ ⟨a', x'⟩
  simp only [kronecker_apply, Matrix.sum_apply, Finset.sum_mul]

lemma kron_sum {β : Type*} (t : Finset β) (P : Matrix ι ι ℂ) (M : β → Matrix κ κ ℂ) :
    P ⊗ₖ (∑ b ∈ t, M b) = ∑ b ∈ t, P ⊗ₖ M b := by
  ext ⟨a, x⟩ ⟨a', x'⟩
  simp only [kronecker_apply, Matrix.sum_apply, Finset.mul_sum]

lemma sub_kron (M M' : Matrix ι ι ℂ) (P : Matrix κ κ ℂ) :
    (M - M') ⊗ₖ P = M ⊗ₖ P - M' ⊗ₖ P := by
  ext ⟨a, x⟩ ⟨a', x'⟩
  simp only [kronecker_apply, Matrix.sub_apply, sub_mul]

lemma kron_sub (P : Matrix ι ι ℂ) (M M' : Matrix κ κ ℂ) :
    P ⊗ₖ (M - M') = P ⊗ₖ M - P ⊗ₖ M' := by
  ext ⟨a, x⟩ ⟨a', x'⟩
  simp only [kronecker_apply, Matrix.sub_apply, mul_sub]

lemma trR_kron_mul_kron (P Q : Matrix ι ι ℂ) (D D' : Matrix κ κ ℂ) :
    trR ((P ⊗ₖ D) * (Q ⊗ₖ D')) = ntr (D * D') • (P * Q) := by
  rw [← mul_kronecker_mul, trR_kron]

lemma trR_one_kron_comm (Y : Matrix κ κ ℂ) (Z : Matrix (ι × κ) (ι × κ) ℂ) :
    trR (((1 : Matrix ι ι ℂ) ⊗ₖ Y) * Z) = trR (Z * ((1 : Matrix ι ι ℂ) ⊗ₖ Y)) := by
  ext a a'
  simp only [trR_apply, onekron_mul_apply, mul_onekron_apply]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  ring

lemma trR_conjTranspose (M : Matrix (ι × κ) (ι × κ) ℂ) : trR Mᴴ = (trR M)ᴴ := by
  ext a a'
  simp only [trR_apply, conjTranspose_apply, star_mul', star_sum, star_inv₀, star_natCast]

lemma trL_conjTranspose (M : Matrix (ι × κ) (ι × κ) ℂ) : trL Mᴴ = (trL M)ᴴ := by
  ext x x'
  simp only [trL_apply, conjTranspose_apply, star_mul', star_sum, star_inv₀, star_natCast]

lemma trR_kron_one [Nonempty κ] (M : Matrix ι ι ℂ) : trR (M ⊗ₖ (1 : Matrix κ κ ℂ)) = M := by
  rw [trR_kron, ntr_one, one_smul]

lemma trR_one [Nonempty κ] : trR (1 : Matrix (ι × κ) (ι × κ) ℂ) = 1 := by
  rw [← one_kronecker_one, trR_kron_one]

/-- `Re Tr(M^* M) = Σ |M_ij|²`. -/
lemma re_trace_conjTranspose_mul_self (M : Matrix ι ι ℂ) :
    (trace (Mᴴ * M)).re = ∑ i, ∑ j, Complex.normSq (M j i) := by
  rw [trace, Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [Complex.normSq_apply]; simp [Complex.mul_re]

lemma re_ntr_eq (M : Matrix ι ι ℂ) :
    (ntr M).re = (Fintype.card ι : ℝ)⁻¹ * (trace M).re := by
  have hc : ((Fintype.card ι : ℂ)⁻¹) = (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [ntr, hc, Complex.re_ofReal_mul]

lemma re_ntr_conjTranspose_mul_self_nonneg (M : Matrix ι ι ℂ) : 0 ≤ (ntr (Mᴴ * M)).re := by
  rw [re_ntr_eq, re_trace_conjTranspose_mul_self]
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

lemma re_ntr_conjTranspose_mul_self_pos (M : Matrix ι ι ℂ) (hM : M ≠ 0) :
    0 < (ntr (Mᴴ * M)).re := by
  obtain ⟨j, i, hji⟩ : ∃ j i, M j i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hM (Matrix.ext hcon)
  have hne : Nonempty ι := ⟨i⟩
  rw [re_ntr_eq, re_trace_conjTranspose_mul_self]
  apply mul_pos (by have := Fintype.card_pos (α := ι); positivity)
  calc (0 : ℝ) < Complex.normSq (M j i) := Complex.normSq_pos.mpr hji
    _ ≤ ∑ j', Complex.normSq (M j' i) :=
        Finset.single_le_sum (f := fun j' => Complex.normSq (M j' i))
          (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', Complex.normSq (M j' i') :=
        Finset.single_le_sum (f := fun i' => ∑ j', Complex.normSq (M j' i'))
          (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)

lemma eq_zero_of_re_ntr_conjTranspose_mul_self (M : Matrix ι ι ℂ)
    (h : (ntr (Mᴴ * M)).re ≤ 0) : M = 0 := by
  by_contra hM
  exact absurd h (not_le.mpr (re_ntr_conjTranspose_mul_self_pos M hM))

/-- The `(u - iZ) N (u + iZ)` expansion for `Z² = W`. -/
lemma sandwich (Z N : Matrix ι ι ℂ) (u Ws : ℝ) (hZ : Z * Z = (Ws : ℂ) • 1) :
    ((u : ℂ) • 1 - Complex.I • Z) * N * ((u : ℂ) • 1 + Complex.I • Z)
      = ((u : ℂ) ^ 2 + Ws) • N + (Complex.I * u) • (N * Z - Z * N)
        - (1 / 2 : ℂ) • (Z * (Z * N - N * Z) - (Z * N - N * Z) * Z) := by
  have key : Z * (Z * N - N * Z) - (Z * N - N * Z) * Z
      = (2 * Ws : ℂ) • N - (2 : ℂ) • (Z * N * Z) := by
    have e1 : Z * (Z * N) = (Ws : ℂ) • N := by rw [← mul_assoc, hZ, smul_mul_assoc, one_mul]
    have e2 : N * Z * Z = (Ws : ℂ) • N := by rw [mul_assoc, hZ, mul_smul_comm, mul_one]
    rw [mul_sub, sub_mul, e1, e2, ← mul_assoc]
    rw [two_mul, add_smul, two_smul]
    abel
  rw [key]
  simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_one, smul_smul, smul_sub, smul_add]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  simp only [hI]
  module

/-- The `(u + iZ) N (u - iZ)` expansion for `Z² = W`. -/
lemma sandwich' (Z N : Matrix ι ι ℂ) (u Ws : ℝ) (hZ : Z * Z = (Ws : ℂ) • 1) :
    ((u : ℂ) • 1 + Complex.I • Z) * N * ((u : ℂ) • 1 - Complex.I • Z)
      = ((u : ℂ) ^ 2 + Ws) • N - (Complex.I * u) • (N * Z - Z * N)
        - (1 / 2 : ℂ) • (Z * (Z * N - N * Z) - (Z * N - N * Z) * Z) := by
  have key : Z * (Z * N - N * Z) - (Z * N - N * Z) * Z
      = (2 * Ws : ℂ) • N - (2 : ℂ) • (Z * N * Z) := by
    have e1 : Z * (Z * N) = (Ws : ℂ) • N := by rw [← mul_assoc, hZ, smul_mul_assoc, one_mul]
    have e2 : N * Z * Z = (Ws : ℂ) • N := by rw [mul_assoc, hZ, mul_smul_comm, mul_one]
    rw [mul_sub, sub_mul, e1, e2, ← mul_assoc]
    rw [two_mul, add_smul, two_smul]
    abel
  rw [key]
  simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_one, smul_smul, smul_sub, smul_add]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  simp only [hI]
  module

/-- If `H` commutes with `P` and `Q`, it commutes with `[P, Q]`. -/
lemma comm_of_comm_comm (H P Q : Matrix ι ι ℂ) (hP : H * P = P * H) (hQ : H * Q = Q * H) :
    H * (P * Q - Q * P) = (P * Q - Q * P) * H := by
  calc H * (P * Q - Q * P) = (H * P) * Q - (H * Q) * P := by noncomm_ring
    _ = (P * H) * Q - (Q * H) * P := by rw [hP, hQ]
    _ = P * (H * Q) - Q * (H * P) := by noncomm_ring
    _ = P * (Q * H) - Q * (P * H) := by rw [hP, hQ]
    _ = (P * Q - Q * P) * H := by noncomm_ring

/-- A Hermitian scalar matrix is a real multiple of the identity. -/
lemma real_of_herm_scalar [Nonempty ι] (M : Matrix ι ι ℂ) (hM : Mᴴ = M) (z : ℂ)
    (hz : M = z • 1) : ∃ e : ℝ, M = (e : ℂ) • 1 := by
  obtain ⟨x⟩ := ‹Nonempty ι›
  have h1 := congrFun (congrFun hM x) x
  rw [hz] at h1
  simp only [conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    star_mul', star_one] at h1
  refine ⟨z.re, ?_⟩
  rw [hz, Complex.conj_eq_iff_re.mp h1]

end KronHelpers

/-! ### Structure constants and representations -/

lemma LieAlg.f_anti13 {N : ℕ} (𝔤 : LieAlg N) (b c e : Fin N) : 𝔤.f e c b = -𝔤.f b c e := by
  rw [𝔤.f_anti c e b, 𝔤.f_cyc b c e]

namespace Rep

variable {N : ℕ} {𝔤 : LieAlg N} {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Rep 𝔤 ι)

lemma act_single (b : Fin N) : A.act (Pi.single b 1) = A.T b := by
  unfold act
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hc; simp [Pi.single_apply, hc]
  · simp

/-- On a space of dimension at least two, `c = τ(T^b T^b) > 0`. -/
lemma cT_pos (i j : ι) (hij : i ≠ j) : 0 < A.cT := by
  by_contra hle
  push Not at hle
  have hz : ∀ c, A.T c = 0 := by
    intro c
    apply eq_zero_of_re_ntr_conjTranspose_mul_self
    rw [A.herm, A.trace_orth c c, ite_eq_left_iff.mpr (fun h => absurd rfl h), Complex.ofReal_re]
    exact hle
  obtain ⟨z, hz'⟩ := A.irred (Matrix.single i j 1) (fun c => by rw [hz c, mul_zero, zero_mul])
  have := congrFun (congrFun hz' i) j
  simp [Matrix.single_apply, hij] at this

lemma ntr_T_mul_act (b : Fin N) (y : Fin N → ℝ) :
    ntr (A.T b * A.act y) = (y b : ℂ) * A.cT := by
  unfold act
  rw [Finset.mul_sum, ntr_sum]
  simp_rw [mul_smul_comm, ntr_smul, A.trace_orth, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

lemma act_ne_zero (hc : 0 < A.cT) (y : Fin N → ℝ) (hy : y ≠ 0) : A.act y ≠ 0 := by
  intro h
  apply hy
  funext b
  have h1 := A.ntr_T_mul_act b y
  rw [h, mul_zero, ntr_eq_zero_of_trace _ (trace_zero _ _)] at h1
  have h2 : (y b : ℂ) * A.cT = ((y b * A.cT : ℝ) : ℂ) := by push_cast; rfl
  rw [h2] at h1
  have h3 : y b * A.cT = 0 := by exact_mod_cast h1.symm
  simpa [hc.ne'] using h3

end Rep

/-! ### The site -/

section Site

variable {N n : ℕ}

lemma Setting.nonempty (S : Setting N n) : Nonempty (Fin n) :=
  ⟨⟨0, by have := S.two_le; omega⟩⟩

lemma Setting.cV_pos (S : Setting N n) : 0 < S.V.cT :=
  S.V.cT_pos ⟨0, by have := S.two_le; omega⟩ ⟨1, by have := S.two_le; omega⟩
    (by simp [Fin.ext_iff])

end Site

/-! ### The split Casimir `X = Σ_b T^b ⊗ D^b` -/

section Split

variable {N n : ℕ} {S : Setting N n} {α : Type*} [Fintype α] [DecidableEq α] (A : Rep S.𝔤 α)

/-- The split Casimir `X = Σ_b T^b ⊗ D^b` on `Aux ⊗ V`. -/
def Xof : Matrix (α × Fin n) (α × Fin n) ℂ := ∑ b, A.T b ⊗ₖ S.V.T b

lemma Zof_eq (κX c : ℝ) : Zof A κX c = (κX : ℂ) • Xof A + (c : ℂ) • 1 := rfl

lemma Xof_herm : (Xof A)ᴴ = Xof A := by
  unfold Xof
  rw [conjTranspose_sum]
  simp_rw [conjTranspose_kronecker, A.herm, S.V.herm]

lemma Zof_herm (κX c : ℝ) : (Zof A κX c)ᴴ = Zof A κX c := by
  rw [Zof_eq, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, Xof_herm,
    conjTranspose_one]
  simp only [Complex.star_def, Complex.conj_ofReal]

lemma trR_Xof : trR (Xof A) = 0 := by
  unfold Xof
  rw [trR_sum]
  simp_rw [trR_kron, S.V.ntr_T, zero_smul, Finset.sum_const_zero]

lemma trR_Zof (κX c : ℝ) : trR (Zof A κX c) = (c : ℂ) • 1 := by
  have := S.nonempty
  rw [Zof_eq, trR_add, trR_smul, trR_smul, trR_Xof, trR_one, smul_zero, zero_add]

lemma comm_Xof_kron_one (M : Matrix α α ℂ) :
    Xof A * (M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) - (M ⊗ₖ 1) * Xof A
      = ∑ b, (A.T b * M - M * A.T b) ⊗ₖ S.V.T b := by
  unfold Xof
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro b _
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul, sub_kron]

lemma trR_Xof_mul_sum (K : Fin N → Matrix α α ℂ) :
    trR (Xof A * ∑ b, K b ⊗ₖ S.V.T b) = (S.V.cT : ℂ) • ∑ b, A.T b * K b := by
  unfold Xof
  rw [Finset.sum_mul, trR_sum]
  simp_rw [Finset.mul_sum, trR_sum, trR_kron_mul_kron, S.V.trace_orth, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.smul_sum]

lemma trR_sum_mul_Xof (K : Fin N → Matrix α α ℂ) :
    trR ((∑ b, K b ⊗ₖ S.V.T b) * Xof A) = (S.V.cT : ℂ) • ∑ b, K b * A.T b := by
  unfold Xof
  rw [Finset.sum_mul, trR_sum]
  simp_rw [Finset.mul_sum, trR_sum, trR_kron_mul_kron, S.V.trace_orth, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.smul_sum]

/-- `τ_site [X, [X, M ⊗ 1]] = c_V 𝒞M` (proof of lem:lf-onesite). -/
lemma trR_double_comm (M : Matrix α α ℂ) :
    trR (Xof A * (Xof A * (M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) - (M ⊗ₖ 1) * Xof A)
      - (Xof A * (M ⊗ₖ 1) - (M ⊗ₖ 1) * Xof A) * Xof A) = (S.V.cT : ℂ) • A.cas M := by
  rw [comm_Xof_kron_one, trR_sub, trR_Xof_mul_sum, trR_sum_mul_Xof, ← smul_sub,
    ← Finset.sum_sub_distrib]
  rfl

lemma Zof_comm (κX c : ℝ) (P : Matrix (α × Fin n) (α × Fin n) ℂ) :
    Zof A κX c * P - P * Zof A κX c = (κX : ℂ) • (Xof A * P - P * Xof A) := by
  rw [Zof_eq]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub]
  abel

lemma trR_Zof_double_comm (κX c : ℝ) (M : Matrix α α ℂ) :
    trR (Zof A κX c * (Zof A κX c * (M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) - (M ⊗ₖ 1) * Zof A κX c)
      - (Zof A κX c * (M ⊗ₖ 1) - (M ⊗ₖ 1) * Zof A κX c) * Zof A κX c)
      = ((κX ^ 2 * S.V.cT : ℝ) : ℂ) • A.cas M := by
  rw [Zof_comm A κX c (M ⊗ₖ 1), Zof_comm, mul_smul_comm, smul_mul_assoc, ← smul_sub,
    trR_smul, trR_smul, trR_double_comm, smul_smul, smul_smul]
  congr 1
  push_cast; ring

/-- `τ_site((u - iZ)(M ⊗ 1)(u + iZ)) = (u² + W_s) M - ½ κ_X² c_V 𝒞M`. -/
lemma trR_sandwich (κX c Ws u : ℝ) (hZ : Zof A κX c * Zof A κX c = (Ws : ℂ) • 1)
    (M : Matrix α α ℂ) :
    trR (((u : ℂ) • 1 - Complex.I • Zof A κX c) * (M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))
        * ((u : ℂ) • 1 + Complex.I • Zof A κX c))
      = ((u : ℂ) ^ 2 + Ws) • M - ((κX ^ 2 * S.V.cT / 2 : ℝ) : ℂ) • A.cas M := by
  have := S.nonempty
  rw [sandwich _ _ u Ws hZ, trR_sub, trR_add, trR_smul, trR_smul, trR_smul, trR_kron_one,
    trR_sub, trR_mul_kron, trR_kron_mul, trR_Zof, trR_Zof_double_comm]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_self, smul_zero, add_zero,
    smul_smul]
  congr 2
  push_cast; ring

/-- `τ_site((u + iZ)(M ⊗ 1)(u - iZ)) = (u² + W_s) M - ½ κ_X² c_V 𝒞M`. -/
lemma trR_sandwich' (κX c Ws u : ℝ) (hZ : Zof A κX c * Zof A κX c = (Ws : ℂ) • 1)
    (M : Matrix α α ℂ) :
    trR (((u : ℂ) • 1 + Complex.I • Zof A κX c) * (M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))
        * ((u : ℂ) • 1 - Complex.I • Zof A κX c))
      = ((u : ℂ) ^ 2 + Ws) • M - ((κX ^ 2 * S.V.cT / 2 : ℝ) : ℂ) • A.cas M := by
  have := S.nonempty
  rw [sandwich' _ _ u Ws hZ, trR_sub, trR_sub, trR_smul, trR_smul, trR_smul, trR_kron_one,
    trR_sub, trR_mul_kron, trR_kron_mul, trR_Zof, trR_Zof_double_comm]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_self, smul_zero, sub_zero,
    smul_smul]
  congr 2
  push_cast; ring

lemma inv_sqrt_mul_inv_sqrt (x : ℝ) (hx : 0 < x) :
    ((Real.sqrt x)⁻¹ : ℂ) * ((Real.sqrt x)⁻¹ : ℂ) = ((x⁻¹ : ℝ) : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hx.le, Complex.ofReal_inv]

lemma Rof_conjTranspose (κX c W u : ℝ) :
    (Rof A κX c W u)ᴴ
      = ((Real.sqrt (u ^ 2 + W))⁻¹ : ℂ) • ((u : ℂ) • 1 - Complex.I • Zof A κX c) := by
  unfold Rof
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
    conjTranspose_one, Zof_herm]
  simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal, Complex.conj_I, neg_smul,
    sub_eq_add_neg]

lemma conj_Rof (κX c W u : ℝ) (hW : 0 < u ^ 2 + W) (P : Matrix (α × Fin n) (α × Fin n) ℂ) :
    (Rof A κX c W u)ᴴ * P * Rof A κX c W u
      = (((u ^ 2 + W)⁻¹ : ℝ) : ℂ) • (((u : ℂ) • 1 - Complex.I • Zof A κX c) * P
          * ((u : ℂ) • 1 + Complex.I • Zof A κX c)) := by
  rw [Rof_conjTranspose]
  unfold Rof
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, inv_sqrt_mul_inv_sqrt _ hW]

lemma conj_Rof' (κX c W u : ℝ) (hW : 0 < u ^ 2 + W) (P : Matrix (α × Fin n) (α × Fin n) ℂ) :
    Rof A κX c W u * P * (Rof A κX c W u)ᴴ
      = (((u ^ 2 + W)⁻¹ : ℝ) : ℂ) • (((u : ℂ) • 1 + Complex.I • Zof A κX c) * P
          * ((u : ℂ) • 1 - Complex.I • Zof A κX c)) := by
  rw [Rof_conjTranspose]
  unfold Rof
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, inv_sqrt_mul_inv_sqrt _ hW]

/-- (R1) makes `R(u)` unitary. -/
lemma Rof_unitary (κX c Ws u : ℝ) (hW : 0 < u ^ 2 + Ws)
    (hZ : Zof A κX c * Zof A κX c = (Ws : ℂ) • 1) :
    (Rof A κX c Ws u)ᴴ * Rof A κX c Ws u = 1 ∧ Rof A κX c Ws u * (Rof A κX c Ws u)ᴴ = 1 := by
  have h1 := conj_Rof A κX c Ws u hW 1
  have h2 := conj_Rof' A κX c Ws u hW 1
  rw [mul_one] at h1 h2
  rw [sandwich _ _ u Ws hZ] at h1
  rw [sandwich' _ _ u Ws hZ] at h2
  simp only [mul_one, one_mul, sub_self, smul_zero, add_zero, sub_zero, mul_zero, zero_mul]
    at h1 h2
  have hne : ((u : ℂ) ^ 2 + Ws) ≠ 0 := by exact_mod_cast hW.ne'
  constructor
  · rw [h1, smul_smul]
    convert one_smul ℂ (1 : Matrix (α × Fin n) (α × Fin n) ℂ) using 2
    push_cast; field_simp
  · rw [h2, smul_smul]
    convert one_smul ℂ (1 : Matrix (α × Fin n) (α × Fin n) ℂ) using 2
    push_cast; field_simp

/-- Infinitesimal invariance of `X`: `[X, T^c ⊗ 1 + 1 ⊗ D^c] = 0`. -/
lemma Xof_comm_E (c : Fin N) :
    Xof A * (A.T c ⊗ₖ 1 + 1 ⊗ₖ S.V.T c) = (A.T c ⊗ₖ 1 + 1 ⊗ₖ S.V.T c) * Xof A := by
  rw [← sub_eq_zero]
  have h1 : Xof A * (A.T c ⊗ₖ 1) - (A.T c ⊗ₖ 1) * Xof A
      = ∑ b, ∑ e, (Complex.I * S.𝔤.f b c e) • (A.T e ⊗ₖ S.V.T b) := by
    rw [comm_Xof_kron_one]
    apply Finset.sum_congr rfl; intro b _
    rw [A.comm, smul_kronecker, sum_kron, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro e _
    rw [smul_kronecker, smul_smul]
  have h2 : Xof A * (1 ⊗ₖ S.V.T c) - (1 ⊗ₖ S.V.T c) * Xof A
      = ∑ b, ∑ e, (Complex.I * S.𝔤.f b c e) • (A.T b ⊗ₖ S.V.T e) := by
    unfold Xof
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro b _
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul, ← kron_sub, S.V.comm,
      kronecker_smul, kron_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro e _
    rw [kronecker_smul, smul_smul]
  have h3 : ∑ b, ∑ e, (Complex.I * S.𝔤.f b c e) • (A.T e ⊗ₖ S.V.T b)
      = -∑ b, ∑ e, (Complex.I * S.𝔤.f b c e) • (A.T b ⊗ₖ S.V.T e) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro b _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro e _
    rw [S.𝔤.f_anti13 b c e]
    push_cast
    rw [mul_neg, neg_smul]
  have h4 : Xof A * (A.T c ⊗ₖ 1 + 1 ⊗ₖ S.V.T c) - (A.T c ⊗ₖ 1 + 1 ⊗ₖ S.V.T c) * Xof A
      = (Xof A * (A.T c ⊗ₖ 1) - (A.T c ⊗ₖ 1) * Xof A)
        + (Xof A * (1 ⊗ₖ S.V.T c) - (1 ⊗ₖ S.V.T c) * Xof A) := by
    rw [mul_add, add_mul]; abel
  rw [h4, h1, h2, h3, neg_add_cancel]

lemma act_kron_add (y : Fin N → ℝ) :
    A.act y ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) + (1 : Matrix α α ℂ) ⊗ₖ S.V.act y
      = ∑ b, (y b : ℂ) • (A.T b ⊗ₖ 1 + 1 ⊗ₖ S.V.T b) := by
  unfold Rep.act
  rw [sum_kron, kron_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro b _
  rw [smul_kronecker, kronecker_smul, smul_add]

lemma Xof_comm_act (y : Fin N → ℝ) :
    Xof A * (A.act y ⊗ₖ 1 + 1 ⊗ₖ S.V.act y) = (A.act y ⊗ₖ 1 + 1 ⊗ₖ S.V.act y) * Xof A := by
  rw [act_kron_add, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro b _
  rw [mul_smul_comm, smul_mul_assoc, Xof_comm_E]

lemma Zof_comm_of (κX c : ℝ) (P : Matrix (α × Fin n) (α × Fin n) ℂ)
    (hP : Xof A * P = P * Xof A) : Zof A κX c * P = P * Zof A κX c := by
  rw [← sub_eq_zero, Zof_comm, sub_eq_zero.mpr hP, smul_zero]

lemma Rof_comm_of (κX c W u : ℝ) (P : Matrix (α × Fin n) (α × Fin n) ℂ)
    (hP : Xof A * P = P * Xof A) : Rof A κX c W u * P = P * Rof A κX c W u := by
  unfold Rof
  have hZ := Zof_comm_of A κX c P hP
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hZ]

end Split

/-! ### lem:lf-onesite -/

/-- **lem:lf-onesite** (i), (ii), (iv). -/
theorem lfOnesite : LfOnesite := by
  intro N n S α _ _ A κX c Ws hW hZ
  have := S.nonempty
  have hWu : ∀ u : ℝ, 0 < u ^ 2 + Ws := fun u => by positivity
  -- the Rayleigh factor `λ`
  have hlam : ∀ (u : ℝ) (y : Fin N → ℝ),
      (((u ^ 2 + Ws)⁻¹ : ℝ) : ℂ) • (((u : ℂ) ^ 2 + Ws) • A.act y
        - ((κX ^ 2 * S.V.cT / 2 : ℝ) : ℂ) • A.cas (A.act y))
      = ((1 - κX ^ 2 * S.V.cT * S.𝔤.Cadj / 2 / (u ^ 2 + Ws) : ℝ) : ℂ) • A.act y := by
    intro u y
    rw [A.cas_act, smul_smul, ← sub_smul, smul_smul]
    congr 1
    have hne : ((u : ℂ) ^ 2 + Ws) ≠ 0 := by exact_mod_cast (hWu u).ne'
    push_cast
    field_simp
  -- invariance
  have hRE : ∀ (u : ℝ) (y : Fin N → ℝ), Rof A κX c Ws u * (A.act y ⊗ₖ 1 + 1 ⊗ₖ S.V.act y)
      = (A.act y ⊗ₖ 1 + 1 ⊗ₖ S.V.act y) * Rof A κX c Ws u :=
    fun u y => Rof_comm_of A κX c Ws u _ (Xof_comm_act A y)
  have hlamQ : ∀ (y : Fin N → ℝ) (u : ℝ),
      trR ((Rof A κX c Ws u)ᴴ * (A.act y ⊗ₖ 1) * Rof A κX c Ws u)
        = ((1 - κX ^ 2 * S.V.cT * S.𝔤.Cadj / 2 / (u ^ 2 + Ws) : ℝ) : ℂ) • A.act y ∧
      trR (Rof A κX c Ws u * (A.act y ⊗ₖ 1) * (Rof A κX c Ws u)ᴴ)
        = ((1 - κX ^ 2 * S.V.cT * S.𝔤.Cadj / 2 / (u ^ 2 + Ws) : ℝ) : ℂ) • A.act y := by
    intro y u
    constructor
    · rw [conj_Rof A κX c Ws u (hWu u), trR_smul, trR_sandwich A κX c Ws u hZ, hlam]
    · rw [conj_Rof' A κX c Ws u (hWu u), trR_smul, trR_sandwich' A κX c Ws u hZ, hlam]
  refine ⟨?_, hlamQ, ?_, ?_, ?_⟩
  · -- (i) at `u = 0`
    intro M
    rw [conj_Rof A κX c Ws 0 (hWu 0), trR_smul, trR_sandwich A κX c Ws 0 hZ, smul_sub,
      smul_smul, smul_smul]
    have hne : (Ws : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
    congr 1
    · convert one_smul ℂ M using 2
      push_cast; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      field_simp
    · congr 1
      push_cast; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      field_simp
  · -- (ii)
    intro y u
    obtain ⟨hu1, hu2⟩ := Rof_unitary A κX c Ws u (hWu u) hZ
    have hq : (1 : Matrix α α ℂ) ⊗ₖ S.V.act y
        = (A.act y ⊗ₖ 1 + 1 ⊗ₖ S.V.act y) - A.act y ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := by
      abel
    have hE1 : (Rof A κX c Ws u)ᴴ * (A.act y ⊗ₖ 1 + 1 ⊗ₖ S.V.act y) * Rof A κX c Ws u
        = A.act y ⊗ₖ 1 + 1 ⊗ₖ S.V.act y := by
      rw [mul_assoc, ← hRE, ← mul_assoc, hu1, one_mul]
    have hE2 : Rof A κX c Ws u * (A.act y ⊗ₖ 1 + 1 ⊗ₖ S.V.act y) * (Rof A κX c Ws u)ᴴ
        = A.act y ⊗ₖ 1 + 1 ⊗ₖ S.V.act y := by
      rw [hRE, mul_assoc, hu2, mul_one]
    have htrE : trR (A.act y ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) + (1 : Matrix α α ℂ) ⊗ₖ S.V.act y)
        = A.act y := by
      rw [trR_add, trR_kron_one, trR_kron, S.V.ntr_act, zero_smul, add_zero]
    have hfin : A.act y - ((1 - κX ^ 2 * S.V.cT * S.𝔤.Cadj / 2 / (u ^ 2 + Ws) : ℝ) : ℂ) • A.act y
        = ((κX ^ 2 * S.V.cT * S.𝔤.Cadj / 2 / (u ^ 2 + Ws) : ℝ) : ℂ) • A.act y := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, sub_sub_cancel]
    constructor
    · rw [hq, mul_sub, sub_mul, trR_sub, hE1, htrE, (hlamQ y u).1, hfin]
    · rw [hq, mul_sub, sub_mul, trR_sub, hE2, htrE, (hlamQ y u).2, hfin]
  · -- (iv), first part
    intro b u
    exact Rof_comm_of A κX c Ws u _ (Xof_comm_E A b)
  · -- (iv), second part
    intro y
    exact Zof_comm_of A κX c _ (Xof_comm_act A y)

/-! ### Partial traces of the bond -/

section Bond

variable {N n : ℕ}

/-- `τ_0(h)` is a real scalar: it commutes with the irreducible `D^b` and is Hermitian. -/
lemma Setting.trL_h_scalar (S : Setting N n) : ∃ e : ℝ, trL S.h = (e : ℂ) • 1 := by
  have := S.nonempty
  obtain ⟨z, hz⟩ := S.V.irred (trL S.h) (by
    intro b
    have h1 := congrArg trL (S.h_inv b)
    rw [mul_add, add_mul, trL_add, trL_add, trL_mul_one_kron, trL_one_kron_mul,
      trL_kron_one_comm] at h1
    exact add_left_cancel h1)
  exact real_of_herm_scalar _ (by rw [← trL_conjTranspose, S.h_herm]) z hz

/-- `τ_1(h)` is a real scalar. -/
lemma Setting.trR_h_scalar (S : Setting N n) : ∃ e : ℝ, trR S.h = (e : ℂ) • 1 := by
  have := S.nonempty
  obtain ⟨z, hz⟩ := S.V.irred (trR S.h) (by
    intro b
    have h1 := congrArg trR (S.h_inv b)
    rw [mul_add, add_mul, trR_add, trR_add, trR_mul_kron, trR_kron_mul, trR_one_kron_comm] at h1
    exact add_right_cancel h1)
  exact real_of_herm_scalar _ (by rw [← trR_conjTranspose, S.h_herm]) z hz

/-- Charge conservation on a bond: `[h, q ⊗ 1 + 1 ⊗ q] = 0`. -/
lemma Setting.h_comm_act (S : Setting N n) (y : Fin N → ℝ) :
    S.h * (S.V.act y ⊗ₖ 1 + 1 ⊗ₖ S.V.act y) = (S.V.act y ⊗ₖ 1 + 1 ⊗ₖ S.V.act y) * S.h := by
  rw [act_kron_add S.V y, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro b _
  rw [mul_smul_comm, smul_mul_assoc, S.h_inv b]

/-- If `h` commutes with every `1 ⊗ D^b`, it is a scalar: its `D^b`-blocks are scalars by
irreducibility, so `h ∈ M_n ⊗ 1`, and invariance makes the remaining factor a scalar. -/
lemma Setting.h_scalar_of_comm (S : Setting N n)
    (hc : ∀ b, S.h * (1 ⊗ₖ S.V.T b) = (1 ⊗ₖ S.V.T b) * S.h) : ∃ z : ℂ, S.h = z • 1 := by
  have hne := S.nonempty
  have hblock : ∀ x x', ∃ z : ℂ, (Matrix.of fun y y' => S.h (x, y) (x', y')) = z • 1 := by
    intro x x'
    apply S.V.irred
    intro b
    ext y y'
    have := congrFun (congrFun (hc b) (x, y)) (x', y')
    rw [mul_onekron_apply, onekron_mul_apply] at this
    simpa [Matrix.mul_apply] using this
  choose z hz using hblock
  have hh : S.h = Matrix.of z ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext ⟨x, y⟩ ⟨x', y'⟩
    have := congrFun (congrFun (hz x x') y) y'
    simp only [of_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [kronecker_apply, of_apply, ← this]
  obtain ⟨w, hw⟩ := S.V.irred (Matrix.of z) (by
    intro b
    have h1 := S.h_inv b
    rw [mul_add, add_mul, hc b] at h1
    have h2 : S.h * (S.V.T b ⊗ₖ 1) = (S.V.T b ⊗ₖ 1) * S.h := add_right_cancel h1
    rw [hh, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul] at h2
    obtain ⟨y0⟩ := hne
    ext x x'
    have := congrFun (congrFun h2 (x, y0)) (x', y0)
    simpa [kronecker_apply] using this)
  exact ⟨w, by rw [hh, hw, smul_kronecker, one_kronecker_one]⟩

/-- If `h` commutes with `1 ⊗ π_V(y)` for some `y ≠ 0`, it commutes with every `1 ⊗ D^b`: the
`v` with `[h, 1 ⊗ π_V(v)] = 0` form an `ad`-invariant subspace, which is everything by
simplicity. -/
lemma Setting.comm_all_of_comm (S : Setting N n) (y : Fin N → ℝ) (hy0 : y ≠ 0)
    (hy : S.h * (1 ⊗ₖ S.V.act y) = (1 ⊗ₖ S.V.act y) * S.h) (b : Fin N) :
    S.h * (1 ⊗ₖ S.V.T b) = (1 ⊗ₖ S.V.T b) * S.h := by
  let Sub : Submodule ℝ (Fin N → ℝ) :=
    { carrier := {v | S.h * (1 ⊗ₖ S.V.act v) = (1 ⊗ₖ S.V.act v) * S.h}
      add_mem' := by
        intro v w hv hw
        simp only [Set.mem_ofPred_eq] at *
        rw [S.V.act_add, kronecker_add, mul_add, add_mul, hv, hw]
      zero_mem' := by simp [S.V.act_zero]
      smul_mem' := by
        intro r v hv
        simp only [Set.mem_ofPred_eq] at *
        rw [S.V.act_smul, kronecker_smul, mul_smul_comm, smul_mul_assoc, hv] }
  have hinv : ∀ b, ∀ v ∈ Sub, (fun e => ∑ c, S.𝔤.f b c e * v c) ∈ Sub := by
    intro b v hv
    change S.h * (1 ⊗ₖ S.V.act v) = (1 ⊗ₖ S.V.act v) * S.h at hv
    change S.h * (1 ⊗ₖ S.V.act _) = (1 ⊗ₖ S.V.act _) * S.h
    have hq : S.V.act (fun e => ∑ c, S.𝔤.f b c e * v c)
        = (-Complex.I) • (S.V.T b * S.V.act v - S.V.act v * S.V.T b) := by
      rw [S.V.comm_act, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    have hE : (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (S.V.T b * S.V.act v - S.V.act v * S.V.T b)
        = (S.V.T b ⊗ₖ 1 + 1 ⊗ₖ S.V.T b) * (1 ⊗ₖ S.V.act v)
          - (1 ⊗ₖ S.V.act v) * (S.V.T b ⊗ₖ 1 + 1 ⊗ₖ S.V.T b) := by
      simp only [add_mul, mul_add, ← mul_kronecker_mul, one_mul, mul_one, kron_sub]
      abel
    rw [hq, kronecker_smul, hE, mul_smul_comm, smul_mul_assoc,
      comm_of_comm_comm _ _ _ (S.h_inv b) hv]
  have htop : Sub = ⊤ := (S.𝔤.simple Sub hinv).resolve_left (fun hbot => hy0 (by
    have hmem : y ∈ Sub := hy
    rw [hbot] at hmem
    exact (Submodule.mem_bot ℝ).mp hmem))
  have hmem : Pi.single b 1 ∈ Sub := htop ▸ Submodule.mem_top
  change S.h * (1 ⊗ₖ S.V.act (Pi.single b 1)) = (1 ⊗ₖ S.V.act (Pi.single b 1)) * S.h at hmem
  rwa [S.V.act_single] at hmem

end Bond

/-! ### lem:lf-onesite (iii) and lem:lf-current -/

/-- **lem:lf-onesite** (iii): `τ_0(R_0 h_01 R_0^*) = e_h + Z_1/W`. -/
theorem lfOnesiteIII : LfOnesiteIII := by
  intro N n S α _ _ A κX c Ws hW hZ u hR2
  have := S.nonempty
  have hWu : 0 < u ^ 2 + Ws := by positivity
  obtain ⟨e, he⟩ := S.trL_h_scalar
  set Z := Zof A κX c with hZdef
  set L : Matrix (α × Fin n) (α × Fin n) ℂ := (u : ℂ) • 1 + Complex.I • Z with hL
  set L' : Matrix (α × Fin n) (α × Fin n) ℂ := (u : ℂ) • 1 - Complex.I • Z with hL'
  set W : ℂ := ((u ^ 2 + Ws : ℝ) : ℂ) with hWdef
  have hW0 : W ≠ 0 := by rw [hWdef]; exact_mod_cast hWu.ne'
  have hLL' : L * L' = W • 1 := by
    have h := sandwich' Z 1 u Ws hZ
    simp only [mul_one, one_mul, sub_self, smul_zero, sub_zero, mul_zero, zero_mul] at h
    rw [h, hWdef]; push_cast; rfl
  have hL'L : L' * L = W • 1 := by
    have h := sandwich Z 1 u Ws hZ
    simp only [mul_one, one_mul, sub_self, smul_zero, add_zero, sub_zero, mul_zero, zero_mul] at h
    rw [h, hWdef]; push_cast; rfl
  set L0 := emb12 (κ' := Fin n) L with hL0
  set L1 := emb13 (κ := Fin n) L with hL1
  set L0' := emb12 (κ' := Fin n) L' with hL0'
  set L1' := emb13 (κ := Fin n) L' with hL1'
  set H := emb23 (ι := α) S.h with hH
  have e0 : L0 * L0' = W • 1 := by rw [hL0, hL0', ← emb12_mul, hLL', emb12_smul, emb12_one]
  have e1 : L1' * L1 = W • 1 := by rw [hL1, hL1', ← emb13_mul, hL'L, emb13_smul, emb13_one]
  have key : L0 * H * L0' = L1' * H * L1 + Complex.I • (L1' - L0') := by
    have h := congrArg (fun T => L1' * T * L0') hR2
    simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul] at h
    have t1 : L1' * (H * (L1 * L0)) * L0' = W • (L1' * H * L1) := by
      calc _ = L1' * H * L1 * (L0 * L0') := by simp only [mul_assoc]
        _ = _ := by rw [e0, mul_smul_comm, mul_one]
    have t2 : L1' * (L1 * L0 * H) * L0' = W • (L0 * H * L0') := by
      calc _ = (L1' * L1) * (L0 * H * L0') := by simp only [mul_assoc]
        _ = _ := by rw [e1, smul_mul_assoc, one_mul]
    have t3 : L1' * L0 * L0' = W • L1' := by rw [mul_assoc, e0, mul_smul_comm, mul_one]
    have t4 : L1' * L1 * L0' = W • L0' := by rw [e1, smul_mul_assoc, one_mul]
    rw [t1, t2, t3, t4, ← smul_sub, ← smul_sub, smul_comm] at h
    have h' := smul_right_injective _ hW0 h
    have h'' := congrArg (fun T => Complex.I • T) h'
    simp only [smul_smul, Complex.I_mul_I, neg_one_smul, neg_sub] at h''
    rw [← h'']; abel
  have htrL' : trR L' = (u : ℂ) • 1 - Complex.I • ((c : ℂ) • 1) := by
    rw [hL', trR_sub, trR_smul, trR_smul, trR_one, hZdef, trR_Zof]
  have hkr : trR L' ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)
      = (u : ℂ) • 1 - Complex.I • ((c : ℂ) • 1) := by
    rw [htrL', sub_kron, smul_kronecker, smul_kronecker, smul_kronecker, one_kronecker_one]
  have hI : Complex.I • (L' - ((u : ℂ) • 1 - Complex.I • ((c : ℂ) • 1))) = Z - (c : ℂ) • 1 := by
    rw [hL', sub_sub_sub_cancel_left, ← smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul,
      neg_sub]
  have hmid : trMid (L0 * H * L0') = (e * W) • 1 + (Z - (c : ℂ) • 1) := by
    rw [key, trMid_add, trMid_smul, trMid_sub, hL1', hH, hL1, trMid_emb13_mul_mul, trMid_emb23,
      he, trMid_emb13, hL0', trMid_emb12, hkr, hI, kronecker_smul, one_kronecker_one,
      mul_smul_comm, mul_one, smul_mul_assoc, hL'L, smul_smul]
  have hRL : Rof A κX c Ws u = ((Real.sqrt (u ^ 2 + Ws))⁻¹ : ℂ) • L := rfl
  have hRL' : (Rof A κX c Ws u)ᴴ = ((Real.sqrt (u ^ 2 + Ws))⁻¹ : ℂ) • L' := Rof_conjTranspose A _ _ _ _
  refine ⟨e - c / (u ^ 2 + Ws), ?_⟩
  rw [hRL', hRL, emb12_smul, emb12_smul, ← hL0, ← hL0', smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, smul_smul, trMid_smul, inv_sqrt_mul_inv_sqrt _ hWu, hmid]
  rw [smul_add, smul_sub, smul_smul, smul_smul]
  have hne : ((u : ℂ) ^ 2 + (Ws : ℂ)) ≠ 0 := by exact_mod_cast hWu.ne'
  match_scalars <;> rw [hWdef] <;> push_cast <;> field_simp <;> ring

/-- **lem:lf-current**, two-site facts. -/
theorem lfCurrent : LfCurrent := by
  intro N n S y hy0
  have := S.nonempty
  have hcomm := S.h_comm_act y
  obtain ⟨e, he⟩ := S.trL_h_scalar
  obtain ⟨e', he'⟩ := S.trR_h_scalar
  have hqh : (S.V.act y)ᴴ = S.V.act y := S.V.act_herm y
  have hj : (Complex.I • (S.h * (1 ⊗ₖ S.V.act y) - (1 ⊗ₖ S.V.act y) * S.h))ᴴ
      = Complex.I • (S.h * (1 ⊗ₖ S.V.act y) - (1 ⊗ₖ S.V.act y) * S.h) := by
    rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, S.h_herm,
      conjTranspose_kronecker, conjTranspose_one, hqh, Complex.star_def, Complex.conj_I,
      neg_smul, ← smul_neg, neg_sub]
  refine ⟨hcomm, hj, ?_, ?_, ?_, ?_⟩
  · rw [trL_smul, trL_sub, trL_mul_one_kron, trL_one_kron_mul, he, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, sub_self, smul_zero]
  · have hsw : S.h * (1 ⊗ₖ S.V.act y) - (1 ⊗ₖ S.V.act y) * S.h
        = (S.V.act y ⊗ₖ 1) * S.h - S.h * (S.V.act y ⊗ₖ 1) := by
      rw [mul_add, add_mul] at hcomm
      rw [sub_eq_sub_iff_add_eq_add, add_comm]
      exact hcomm
    rw [hsw, trR_smul, trR_sub, trR_kron_mul, trR_mul_kron, he', smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, sub_self, smul_zero]
  · have h := re_ntr_conjTranspose_mul_self_pos (S.V.act y) (S.V.act_ne_zero S.cV_pos y hy0)
    rwa [hqh] at h
  · have hj0 : Complex.I • (S.h * (1 ⊗ₖ S.V.act y) - (1 ⊗ₖ S.V.act y) * S.h) ≠ 0 := by
      intro hz
      have hc : S.h * (1 ⊗ₖ S.V.act y) = (1 ⊗ₖ S.V.act y) * S.h :=
        sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left Complex.I_ne_zero)
      obtain ⟨z, hz'⟩ := S.h_scalar_of_comm (S.comm_all_of_comm y hy0 hc)
      exact S.h_ne z hz'
    have h := re_ntr_conjTranspose_mul_self_pos _ hj0
    rwa [hj] at h

end Kpz.LaxFamily
