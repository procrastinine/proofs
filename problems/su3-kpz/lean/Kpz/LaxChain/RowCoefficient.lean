import Kpz.LaxChain.KappaBound

/-!
# The coefficient `g` of the rapidity rows of a Lax family

In the proof of thm:lax-family, lem:charge-row(iii) becomes
`g = ⟨j_0, b_1⟩ = -(u/W²)τ(N²)` with `N = [Z_1, q_1]`, where
`-τ(N²) = ‖[Z_1, q_1]‖² = 2κγ_sχ` by lem:lf-onesite(i); so `g = 2uκγ_sχ/W²`, the coefficient of
the field `LFibre.overlap`. This file proves the identity for `N` with finite matrices, with
normalized traces `τ` on `Aux_s ⊗ V`:

* `comm_charge_sq`: `τ([Z, Q ⊗ 1]^*[Z, Q ⊗ 1]) = κ_X² c_V C_adj τ_Aux(Q²)` for `Q = π(y)` and
  `Z = κ_X Σ_b T^b ⊗ D^b + c` (no use of (R1): `τ(N^*N) = τ((Q ⊗ 1)[Z,[Z, Q ⊗ 1]])` and
  `τ_site[Z,[Z, M ⊗ 1]] = κ_X² c_V 𝒞M`, `𝒞Q = C_adj Q`);
* `comm_site_charge_sq`: the same for `[Z, 1 ⊗ q]`, `q = π_V(y)`, by invariance
  (lem:lf-onesite(iv));
* `ntr_act_mul_act`: `τ(π(y)²) = c_π Σ_b y_b²`, so `τ_Aux(Q²) = γ_s τ_V(q²)`;
* `comm_site_charge_sq_lax`: for a Lax family, `‖[Z_s, 1 ⊗ q]‖² = 2κγ_sχ` with `χ = τ_V(q²)`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker

namespace Kpz.LaxChain

open Kpz.LaxFamily

section Trace

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The normalized trace of the normalized partial trace is the normalized trace. -/
lemma ntr_trR (X : Matrix (ι × κ) (ι × κ) ℂ) : ntr (trR X) = ntr X := by
  unfold ntr trace
  simp only [diag_apply, trR_apply, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  rw [mul_inv, ← Finset.mul_sum]
  ring

end Trace

/-- `τ(π(y)²) = c_π Σ_b y_b²`. -/
lemma ntr_act_mul_act {N : ℕ} {𝔤 : LieAlg N} {α : Type*} [Fintype α] [DecidableEq α]
    (A : Rep 𝔤 α) (y : Fin N → ℝ) :
    ntr (A.act y * A.act y) = ((A.cT * ∑ b, y b ^ 2 : ℝ) : ℂ) := by
  have e : A.act y * A.act y = ∑ b, (y b : ℂ) • (A.T b * A.act y) := by
    conv_lhs => rw [Rep.act]
    rw [Finset.sum_mul]
    simp only [smul_mul_assoc]
    rfl
  rw [e, ntr_sum]
  simp only [ntr_smul, A.ntr_T_mul_act]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  ring

/-- `‖[Z, Q ⊗ 1]‖² = κ_X² c_V C_adj τ(Q²)` in normalized traces, for `Q = π(y)`. -/
theorem comm_charge_sq {N n : ℕ} (S : Setting N n) {α : Type} [Fintype α] [DecidableEq α]
    (A : Rep S.𝔤 α) (κX c : ℝ) (y : Fin N → ℝ) :
    ntr ((Zof A κX c * (A.act y ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))
          - (A.act y ⊗ₖ 1) * Zof A κX c)ᴴ
        * (Zof A κX c * (A.act y ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))
          - (A.act y ⊗ₖ 1) * Zof A κX c))
      = ((κX ^ 2 * S.V.cT * S.𝔤.Cadj : ℝ) : ℂ) * ntr (A.act y * A.act y) := by
  have := S.nonempty
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Zof A κX c := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix (α × Fin n) (α × Fin n) ℂ,
      M = A.act y ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := ⟨_, rfl⟩
  rw [← hZ, ← hM]
  have hZh : Zᴴ = Z := hZ ▸ Zof_herm A κX c
  have hMh : Mᴴ = M := by rw [hM, conjTranspose_kronecker, conjTranspose_one, A.act_herm]
  have hN : (Z * M - M * Z)ᴴ = -(Z * M - M * Z) := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hZh, hMh]; abel
  rw [hN]
  -- `τ(-N²) = τ(M [Z,[Z,M]])` up to commutators
  have hdiff : -(Z * M - M * Z) * (Z * M - M * Z)
      = M * (Z * (Z * M - M * Z) - (Z * M - M * Z) * Z)
        + ((Z * (M * M * Z) - (M * M * Z) * Z) - (Z * (M * Z * M) - (M * Z * M) * Z)) := by
    noncomm_ring
  rw [hdiff, ntr_add, ntr_sub, ntr_comm_zero, ntr_comm_zero, sub_zero, add_zero, ← ntr_trR, hM,
    trR_kron_mul, ← hM, hZ, hM, trR_Zof_double_comm, A.cas_act, smul_smul, mul_smul_comm,
    ntr_smul]
  congr 1
  push_cast; ring

/-- `‖[Z, 1 ⊗ q]‖² = κ_X² c_V C_adj τ(Q²)` for `q = π_V(y)`, `Q = π(y)`: by invariance
(lem:lf-onesite(iv)), `[Z, 1 ⊗ q] = -[Z, Q ⊗ 1]`. -/
theorem comm_site_charge_sq {N n : ℕ} (S : Setting N n) {α : Type} [Fintype α] [DecidableEq α]
    (A : Rep S.𝔤 α) (κX c : ℝ) (y : Fin N → ℝ) :
    ntr ((Zof A κX c * ((1 : Matrix α α ℂ) ⊗ₖ S.V.act y) - ((1 : Matrix α α ℂ) ⊗ₖ S.V.act y)
          * Zof A κX c)ᴴ
        * (Zof A κX c * ((1 : Matrix α α ℂ) ⊗ₖ S.V.act y) - ((1 : Matrix α α ℂ) ⊗ₖ S.V.act y)
          * Zof A κX c))
      = ((κX ^ 2 * S.V.cT * S.𝔤.Cadj : ℝ) : ℂ) * ntr (A.act y * A.act y) := by
  have hinv := Zof_comm_of A κX c _ (Xof_comm_act A y)
  have e : Zof A κX c * ((1 : Matrix α α ℂ) ⊗ₖ S.V.act y)
      - ((1 : Matrix α α ℂ) ⊗ₖ S.V.act y) * Zof A κX c
      = -(Zof A κX c * (A.act y ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))
          - (A.act y ⊗ₖ 1) * Zof A κX c) := by
    rw [mul_add, add_mul] at hinv
    rw [neg_sub, sub_eq_sub_iff_add_eq_add]
    rw [← sub_eq_zero] at hinv ⊢
    rw [← hinv]
    abel
  rw [e, conjTranspose_neg, neg_mul_neg, comm_charge_sq]

/-- **`‖[Z_s, q_1]‖² = 2κγ_sχ`** (proof of thm:lax-family) for a Lax family, with normalized traces on
`Aux_s ⊗ V`, `q = π_V(y)` and `χ = τ_V(q²)`. -/
theorem comm_site_charge_sq_lax {N n : ℕ} {S : Setting N n} {ι : ℕ → Type}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] (F : LaxData S ι) (s : ℕ) (y : Fin N → ℝ) :
    ntr ((F.Z s * ((1 : Matrix (ι s) (ι s) ℂ) ⊗ₖ S.V.act y)
          - ((1 : Matrix (ι s) (ι s) ℂ) ⊗ₖ S.V.act y) * F.Z s)ᴴ
        * (F.Z s * ((1 : Matrix (ι s) (ι s) ℂ) ⊗ₖ S.V.act y)
          - ((1 : Matrix (ι s) (ι s) ℂ) ⊗ₖ S.V.act y) * F.Z s))
      = ((2 * F.κ * F.γ s : ℝ) : ℂ) * ntr (S.V.act y * S.V.act y) := by
  have h := comm_site_charge_sq S (F.aux s) F.κX (F.c s) y
  have hZ : F.Z s = Zof (F.aux s) F.κX (F.c s) := rfl
  rw [hZ, h, ntr_act_mul_act, ntr_act_mul_act]
  have hcV : S.V.cT ≠ 0 := S.cV_pos.ne'
  unfold LaxData.κ LaxData.γ
  push_cast
  field_simp

end Kpz.LaxChain
