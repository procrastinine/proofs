import Kpz.LaxFamily.OneSite

/-!
# `κ ≤ 2W_s` for a two-eigenvalue Lax family

The proof of thm:lax-family uses the overlap
`⟨j_0, b_n⟩/χ = g λ^{n-1}`, `λ = 1 - κ/W`, `W = u² + W_s`, and sums the geometric series
`Σ_n (λz)^n`, `|z| = 1`. This needs `|λ| < 1`. The manuscript does not state it; it follows from
(R1) alone:

* `re_ntr_trR_le`: the normalized partial trace contracts the normalized Hilbert–Schmidt norm,
  `τ((τ_site M)^*(τ_site M)) ≤ τ(M^*M)`;
* `lambda_abs_le`: by lem:lf-onesite(i) (`Kpz.LaxFamily.lfOnesite`), `λQ = τ_site(R^*(Q ⊗ 1)R)`
  with `R` unitary, so `|λ| ≤ 1` whenever `Q = π(y) ≠ 0`;
* `kappa_le_two_W`: for a Lax family with (R1), `κ ≤ 2W_s` for every `s ≥ 1` with `γ_s ≠ 0`
  (the case `u = 0`). For `u ≠ 0` this gives `κ < 2W`, i.e. `|λ| < 1`.

This is the field `LConsts.W_half` of `Kpz.LaxChain.Defs`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker

namespace Kpz.LaxChain

open Kpz.LaxFamily

section Contraction

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma normSq_avg_le [Nonempty κ] (a : κ → ℂ) :
    Complex.normSq ((Fintype.card κ : ℂ)⁻¹ * ∑ x, a x)
      ≤ (Fintype.card κ : ℝ)⁻¹ * ∑ x, Complex.normSq (a x) := by
  have hk : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  simp only [Complex.normSq_eq_norm_sq]
  rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  have h1 : ‖∑ x, a x‖ ≤ ∑ x, ‖a x‖ := norm_sum_le _ _
  have h2 : (∑ x, ‖a x‖) ^ 2 ≤ (Fintype.card κ : ℝ) * ∑ x, ‖a x‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset κ)) (f := fun x => ‖a x‖)
    simpa using this
  have h3 : ‖∑ x, a x‖ ^ 2 ≤ (∑ x, ‖a x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  calc (Fintype.card κ : ℝ)⁻¹ ^ 2 * ‖∑ x, a x‖ ^ 2
      ≤ (Fintype.card κ : ℝ)⁻¹ ^ 2 * ((Fintype.card κ : ℝ) * ∑ x, ‖a x‖ ^ 2) := by
        gcongr; exact h3.trans h2
    _ = (Fintype.card κ : ℝ)⁻¹ * ∑ x, ‖a x‖ ^ 2 := by field_simp

/-- The normalized partial trace contracts the normalized Hilbert–Schmidt norm. -/
lemma re_ntr_trR_le [Nonempty κ] (M : Matrix (ι × κ) (ι × κ) ℂ) :
    (ntr ((trR M)ᴴ * trR M)).re ≤ (ntr (Mᴴ * M)).re := by
  rw [re_ntr_eq, re_ntr_eq, re_trace_conjTranspose_mul_self, re_trace_conjTranspose_mul_self,
    Fintype.card_prod, Nat.cast_mul]
  simp only [trR_apply]
  have hk : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hι : (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ := by positivity
  calc (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∑ j,
        Complex.normSq ((Fintype.card κ : ℂ)⁻¹ * ∑ x, M (j, x) (i, x))
      ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ j : ι,
        ((Fintype.card κ : ℝ)⁻¹ * ∑ x, Complex.normSq (M (j, x) (i, x))) := by
        gcongr with i _ j _
        exact normSq_avg_le _
    _ = ((Fintype.card ι : ℝ) * Fintype.card κ)⁻¹ * ∑ i : ι, ∑ x : κ, ∑ j : ι,
        Complex.normSq (M (j, x) (i, x)) := by
        rw [mul_inv, mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ((Fintype.card ι : ℝ) * Fintype.card κ)⁻¹ * ∑ p : ι × κ, ∑ q : ι × κ,
        Complex.normSq (M q p) := by
        rw [Fintype.sum_prod_type]
        gcongr with i _ x _
        rw [Fintype.sum_prod_type]
        gcongr with j _
        exact Finset.single_le_sum (f := fun y => Complex.normSq (M (j, y) (i, x)))
          (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ x)

lemma ntr_kron_one [Nonempty κ] (A : Matrix ι ι ℂ) :
    ntr (A ⊗ₖ (1 : Matrix κ κ ℂ)) = ntr A := by
  unfold ntr
  rw [trace_kronecker, trace_one, Fintype.card_prod]
  have : (Fintype.card κ : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  push_cast
  field_simp

end Contraction

/-- For one auxiliary space with `Z² = W_s`, `W_s > 0`, and `Q = π(y) ≠ 0`:
`|1 - κ/(u² + W_s)| ≤ 1`, `κ = ½ κ_X² c_V C_adj` (from lem:lf-onesite(i) and unitarity of
`R(u)`). -/
theorem lambda_abs_le {N n : ℕ} (S : Setting N n) {α : Type} [Fintype α] [DecidableEq α]
    (A : Rep S.𝔤 α) (κX c Ws : ℝ) (hW : 0 < Ws)
    (hZ : Zof A κX c * Zof A κX c = (Ws : ℂ) • 1) (y : Fin N → ℝ) (hy : A.act y ≠ 0) (u : ℝ) :
    |1 - κX ^ 2 * S.V.cT * S.𝔤.Cadj / 2 / (u ^ 2 + Ws)| ≤ 1 := by
  have := S.nonempty
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 1 - κX ^ 2 * S.V.cT * S.𝔤.Cadj / 2 / (u ^ 2 + Ws) := ⟨_, rfl⟩
  rw [← hl]
  have hWu : 0 < u ^ 2 + Ws := by positivity
  obtain ⟨hu1, hu2⟩ := Rof_unitary A κX c Ws u hWu hZ
  have h1 := ((lfOnesite N n S α A κX c Ws hW hZ).2.1 y u).1
  rw [← hl] at h1
  obtain ⟨R, hR⟩ : ∃ R, R = Rof A κX c Ws u := ⟨_, rfl⟩
  rw [← hR] at h1 hu1 hu2
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = A.act y := ⟨_, rfl⟩
  rw [← hQ] at h1 hy
  -- `τ((λQ)^*(λQ)) ≤ τ((R^*(Q⊗1)R)^*(R^*(Q⊗1)R)) = τ(Q^*Q)`
  have hc := re_ntr_trR_le (Rᴴ * (Q ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * R)
  rw [h1] at hc
  have e1 : (Rᴴ * (Q ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * R)ᴴ
      * (Rᴴ * (Q ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * R)
      = Rᴴ * ((Qᴴ * Q) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * R := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker,
      conjTranspose_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R Rᴴ, hu2, Matrix.one_mul, ← Matrix.mul_assoc (Qᴴ ⊗ₖ _),
      ← mul_kronecker_mul, Matrix.mul_one]
  have e2 : ntr (Rᴴ * ((Qᴴ * Q) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * R) = ntr (Qᴴ * Q) := by
    rw [ntr_mul_comm, ← Matrix.mul_assoc, hu2, Matrix.one_mul, ntr_kron_one]
  have e3 : ((l : ℂ) • Q)ᴴ * ((l : ℂ) • Q) = ((l ^ 2 : ℝ) : ℂ) • (Qᴴ * Q) := by
    rw [conjTranspose_smul, smul_mul_smul_comm]
    congr 1
    simp only [Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  rw [e1, e2, e3, ntr_smul, Complex.re_ofReal_mul] at hc
  have hpos : 0 < (ntr (Qᴴ * Q)).re := re_ntr_conjTranspose_mul_self_pos Q hy
  have hl2 : l ^ 2 ≤ 1 := by
    by_contra h
    push_neg at h
    have : 1 * (ntr (Qᴴ * Q)).re < l ^ 2 * (ntr (Qᴴ * Q)).re :=
      mul_lt_mul_of_pos_right h hpos
    linarith
  exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)

/-- **`κ ≤ 2W_s`** for a family with (R1) (def:lax-family): if `y ≠ 0`, then for every
`s ≥ 1` with `γ_s ≠ 0`, `κ = ½ κ_X² c_V C_adj ≤ 2W_s`. -/
theorem kappa_le_two_W {N n : ℕ} {S : Setting N n} {ι : ℕ → Type} [∀ s, Fintype (ι s)]
    [∀ s, DecidableEq (ι s)] (F : LaxData S ι) (hF : F.R1) {y : Fin N → ℝ} (hy : y ≠ 0)
    (s : ℕ) (hs : 1 ≤ s) (hγ : F.γ s ≠ 0) : F.κ ≤ 2 * F.W s := by
  obtain ⟨hW, hZ⟩ := hF s hs
  -- `π_s(y) ≠ 0`
  have hc : (F.aux s).cT ≠ 0 := by
    intro h; apply hγ; unfold LaxData.γ; rw [h, zero_div]
  obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := by
    by_contra h; push_neg at h; exact hy (funext h)
  have hQ : (F.aux s).act y ≠ 0 := by
    intro h0
    have h1 := (F.aux s).ntr_T_mul_act b y
    rw [h0, Matrix.mul_zero, ntr_eq_zero_of_trace _ (trace_zero _ _)] at h1
    have h2 : (y b : ℂ) * (F.aux s).cT = ((y b * (F.aux s).cT : ℝ) : ℂ) := by push_cast; rfl
    rw [h2] at h1
    have h3 : y b * (F.aux s).cT = 0 := by exact_mod_cast h1.symm
    rcases mul_eq_zero.mp h3 with h | h
    · exact hb h
    · exact hc h
  have h := lambda_abs_le S (F.aux s) F.κX (F.c s) (F.W s) hW hZ y hQ 0
  have hκ : F.κX ^ 2 * S.V.cT * S.𝔤.Cadj / 2 = F.κ := rfl
  rw [hκ, show (0 : ℝ) ^ 2 + F.W s = F.W s by ring, abs_le] at h
  have h4 : F.κ / F.W s ≤ 2 := by linarith [h.1]
  rw [div_le_iff₀ hW] at h4
  linarith

end Kpz.LaxChain
