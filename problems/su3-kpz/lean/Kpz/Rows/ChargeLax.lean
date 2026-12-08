import Kpz.Rows.ChargeRow
import Kpz.LaxChain.RowCoefficient
import Kpz.LaxChain.Defs

/-!
# lem:charge-row for a Lax family and the field `overlap`

For the gate `R_s(u)` of a two-eigenvalue Lax family (`laxGate`), the constants of
lem:charge-row are the ones listed in the proof of thm:lax-family:

* `chargeGate_lax`: the hypotheses of `Gate.ChargeGate` with `Q = π_s(y)`, `q = π_V(y)` and
  `λ = 1 - κ/W`, `W = u² + W_s` (lem:lf-onesite (i), (iv));
* `lax_A1`: `⟨q_0, b_0⟩ = κγ_sχ/W` (lem:lf-onesite (ii) and `τ_A(Q²) = γ_sχ`);
* `lax_g`: `g = ⟨j_0, b_1⟩ = 2uκγ_sχ/W²` (lem:lf-onesite (iii), from (R1)–(R2), and
  `‖[Z_s, q_1]‖² = 2κγ_sχ`, `comm_site_charge_sq_lax`);
* `lax_overlap`: **the field `overlap` of `LFibre`** (proof of thm:floor, with
  the constants of the proof of thm:lax-family): `⟨x_k, T_{s,u}(k) e_k⟩ = Σ_m e^{-ikm}(ovj(m-1) - ovj(m))` for `u ≠ 0`, every `k`.

The two-site constant is computed on `Aux_s ⊗ V ⊗ V` (where lem:lf-onesite (iii) is stated) and
transported to the chain by the embedding `th2` of `Kpz/Rows/RowK.lean`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Matrix Finset Kpz.Lax
open scoped Kronecker InnerProductSpace ComplexConjugate

namespace Kpz.Rows

open Kpz.CurrentBound Kpz.Fibre Kpz.LaxChain Kpz.LaxFamily Kpz.Setting

open Kpz.LaxFamily

/-! ### Three tensor factors -/

section Triple

variable {β V : Type*} [Fintype β] [DecidableEq β] [Fintype V] [DecidableEq V]

lemma trace_trMid [Nonempty V] (X : Matrix (β × V × V) (β × V × V) ℂ) :
    trace X = (Fintype.card V : ℂ) * trace (trMid X) := by
  have hc : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [trace, trace]
  simp only [diag_apply, trMid_apply, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]

lemma emb12_kron_one (M : Matrix β β ℂ) :
    emb12 (κ' := V) (M ⊗ₖ (1 : Matrix V V ℂ)) = emb13 (κ := V) (M ⊗ₖ (1 : Matrix V V ℂ)) := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩
  simp only [emb12_apply, emb13_apply, kronecker_apply, Matrix.one_apply]
  split_ifs <;> ring

lemma emb23_one_kron' (Y : Matrix V V ℂ) :
    emb23 (ι := β) ((1 : Matrix V V ℂ) ⊗ₖ Y) = emb13 (κ := V) ((1 : Matrix β β ℂ) ⊗ₖ Y) := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩
  simp only [emb23_apply, emb13_apply, kronecker_apply, Matrix.one_apply]
  split_ifs <;> ring

lemma emb23_sub' (A B : Matrix (V × V) (V × V) ℂ) :
    emb23 (ι := β) (A - B) = emb23 A - emb23 B := by
  ext p p'
  simp only [emb23, Matrix.of_apply, Matrix.sub_apply]
  ring

lemma emb12_mul_emb13_apply (P : Matrix (β × V) (β × V) ℂ) (Y : Matrix V V ℂ) (a a' : β)
    (x x' y y' : V) :
    (emb12 (κ' := V) P * emb13 (κ := V) ((1 : Matrix β β ℂ) ⊗ₖ Y)) (a, x, y) (a', x', y')
      = P (a, x) (a', x') * Y y y' := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (a', x', y)]
  · simp [emb12_apply, emb13_apply, kronecker_apply]
  · rintro ⟨b, z, w⟩ hne
    simp only [emb12_apply, emb13_apply, kronecker_apply, Matrix.one_apply]
    by_cases h1 : y = w
    · by_cases h2 : b = a'
      · by_cases h3 : z = x'
        · exact absurd (by rw [h1, h2, h3]) hne
        · simp [h3]
      · simp [h2]
    · simp [h1]

lemma emb13_mul_emb12_apply (P : Matrix (β × V) (β × V) ℂ) (Y : Matrix V V ℂ) (a a' : β)
    (x x' y y' : V) :
    (emb13 (κ := V) ((1 : Matrix β β ℂ) ⊗ₖ Y) * emb12 (κ' := V) P) (a, x, y) (a', x', y')
      = P (a, x) (a', x') * Y y y' := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (a, x, y')]
  · simp [emb12_apply, emb13_apply, kronecker_apply]; ring
  · rintro ⟨b, z, w⟩ hne
    simp only [emb12_apply, emb13_apply, kronecker_apply, Matrix.one_apply]
    by_cases h1 : a = b
    · by_cases h2 : x = z
      · by_cases h3 : w = y'
        · exact absurd (by rw [← h1, ← h2, h3]) hne
        · simp [h3]
      · simp [h2]
    · simp [h1]

lemma commute_emb12_emb13 (P : Matrix (β × V) (β × V) ℂ) (Y : Matrix V V ℂ) :
    Commute (emb12 (κ' := V) P) (emb13 (κ := V) ((1 : Matrix β β ℂ) ⊗ₖ Y)) := by
  show _ * _ = _ * _
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩
  rw [emb12_mul_emb13_apply, emb13_mul_emb12_apply]

/-- The trace identity behind `g` (proof of lem:charge-row (iii)): for `Z² = W_s` and
`N = Q Z - Z Q`, `Tr(N (u - iZ) Q (u + iZ)) = iu Tr(N²)`. -/
lemma trace_sandwich_comm {m : Type*} [Fintype m] [DecidableEq m] (Z Qa : Matrix m m ℂ) (Ws : ℝ)
    (hZ : Z * Z = (Ws : ℂ) • 1) (u : ℝ) :
    trace ((Qa * Z - Z * Qa) * (((u : ℂ) • 1 - Complex.I • Z) * Qa * ((u : ℂ) • 1 + Complex.I • Z)))
      = ((u : ℂ) * Complex.I) * trace ((Qa * Z - Z * Qa) * (Qa * Z - Z * Qa)) := by
  have hexp : ((u : ℂ) • 1 - Complex.I • Z) * Qa * ((u : ℂ) • 1 + Complex.I • Z)
      = ((u : ℂ) * u) • Qa + ((u : ℂ) * Complex.I) • (Qa * Z - Z * Qa) + Z * Qa * Z := by
    simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul,
      mul_one, smul_smul, smul_sub, smul_add]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    simp only [hI]
    module
  have h1 : trace ((Qa * Z - Z * Qa) * Qa) = 0 := by
    rw [Matrix.sub_mul, trace_sub, Matrix.mul_assoc Qa Z Qa, Matrix.trace_mul_comm Qa (Z * Qa),
      sub_self]
  have h2 : trace ((Qa * Z - Z * Qa) * (Z * Qa * Z)) = 0 := by
    have e1 : Qa * Z * (Z * Qa * Z) = (Ws : ℂ) • (Qa * Qa * Z) := by
      rw [show Qa * Z * (Z * Qa * Z) = Qa * (Z * Z) * Qa * Z by simp only [Matrix.mul_assoc], hZ,
        mul_smul_comm, Matrix.mul_one, smul_mul_assoc, smul_mul_assoc]
    have e2 : trace (Z * Qa * (Z * Qa * Z)) = (Ws : ℂ) * trace (Qa * Z * Qa) := by
      rw [show Z * Qa * (Z * Qa * Z) = (Z * Qa * Z * Qa) * Z by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, show Z * (Z * Qa * Z * Qa) = (Z * Z) * (Qa * Z * Qa) by
          simp only [Matrix.mul_assoc], hZ, smul_mul_assoc, Matrix.one_mul, trace_smul,
        smul_eq_mul]
    rw [Matrix.sub_mul, trace_sub, e1, e2, trace_smul, smul_eq_mul, Matrix.trace_mul_cycle Qa Z Qa,
      sub_self]
  rw [hexp, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, mul_smul_comm, mul_smul_comm,
    trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, h1, h2]
  ring

end Triple

/-! ### The gate of a Lax family -/

section Lax

variable {N n : ℕ} {S : Setting N n} {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]

/-- `λ_s(u) = 1 - κ/(u² + W_s)`. -/
def laxLam (F : LaxData S ι) (s : ℕ) (u : ℝ) : ℝ := 1 - F.κ / (u ^ 2 + F.W s)

/-- **The hypotheses of lem:charge-row for `R_s(u)`** (lem:lf-onesite (i), (iv)). -/
theorem chargeGate_lax [NeZero n] (F : LaxData S ι) (hF1 : F.R1) {s : ℕ} (hs : 1 ≤ s) (u : ℝ)
    (y : Fin N → ℝ) :
    (laxGate F hF1 s hs u).ChargeGate ((F.aux s).act y) (S.V.act y) ((laxLam F s u : ℝ) : ℂ) where
  comm := by
    have h := (lfOnesite N n S (ι s) (F.aux s) F.κX (F.c s) (F.W s) (hF1 s hs).1
      (hF1 s hs).2).2.2.2.2 y
    show Commute (F.R s u) ((F.aux s).act y ⊗ₖ 1 + 1 ⊗ₖ S.V.act y)
    unfold LaxData.R LaxData.L
    exact (((Commute.one_left _).smul_left _).add_left
      ((show Commute (F.Z s) _ from h).smul_left _)).smul_left _
  contract := by
    have h := ((lfOnesite N n S (ι s) (F.aux s) F.κX (F.c s) (F.W s) (hF1 s hs).1
      (hF1 s hs).2).2.1 y u).1
    exact h

/-- `τ_A(Q²) = γ_s χ` for `Q = π_s(y)`, `χ = τ_V(q²)`. -/
lemma ntr_aux_sq (F : LaxData S ι) (s : ℕ) (y : Fin N → ℝ) :
    ntr ((F.aux s).act y * (F.aux s).act y) = ((F.γ s * chi (S.V.act y) : ℝ) : ℂ) := by
  rw [ntr_act_mul_act, chi_act, ntr_act_mul_act, Complex.ofReal_re]
  unfold LaxData.γ
  congr 1
  field_simp [S.cV_pos.ne']

lemma ntr_site_sq (S : Setting N n) (y : Fin N → ℝ) :
    ntr (S.V.act y * S.V.act y) = ((chi (S.V.act y) : ℝ) : ℂ) := by
  rw [chi_act, ntr_act_mul_act, Complex.ofReal_re]

/-- **`⟨q_0, b_0⟩ = κγ_sχ/W`** (lem:charge-row (ii) with lem:lf-onesite (ii)). -/
theorem lax_A1 [NeZero n] (F : LaxData S ι) (hF1 : F.R1) {s : ℕ} (hs : 1 ≤ s) [Nonempty (ι s)]
    (u : ℝ) (y : Fin N → ℝ) :
    ((n : ℂ) ^ 1)⁻¹ * trace ((loc (0 : Fin 1) (S.V.act y))ᴴ
        * (laxGate F hF1 s hs u).Tb ((F.aux s).act y) 1)
      = ((chi (S.V.act y) * (F.κ * F.γ s / (u ^ 2 + F.W s)) : ℝ) : ℂ) := by
  rw [Gate.tauA_Phi_eq, S.V.act_herm]
  have h3 := ((lfOnesite N n S (ι s) (F.aux s) F.κX (F.c s) (F.W s) (hF1 s hs).1
    (hF1 s hs).2).2.2.1 y u).2
  obtain ⟨R, hR⟩ : ∃ R, R = F.R s u := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (F.aux s).act y := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = S.V.act y := ⟨_, rfl⟩
  have h3' : trR (R * ((1 : Matrix (ι s) (ι s) ℂ) ⊗ₖ q) * Rᴴ)
      = ((F.κ / (u ^ 2 + F.W s) : ℝ) : ℂ) • Q := by
    rw [hR, hq, hQ]; exact h3
  unfold Gate.tauA Gate.Phi
  rw [laxGate_R, ← hR, ← hQ, ← hq, map_one, Matrix.mul_one, trace_ptrS]
  rw [show siteHom (ι s) (Fin n) q * (Rᴴ * auxHom (ι s) (Fin n) Q * R)
      = (siteHom (ι s) (Fin n) q * Rᴴ * auxHom (ι s) (Fin n) Q) * R by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm,
    show R * (siteHom (ι s) (Fin n) q * Rᴴ * auxHom (ι s) (Fin n) Q)
      = (R * siteHom (ι s) (Fin n) q * Rᴴ) * auxHom (ι s) (Fin n) Q by simp only [Matrix.mul_assoc]]
  have htr : trace ((R * siteHom (ι s) (Fin n) q * Rᴴ) * auxHom (ι s) (Fin n) Q)
      = (n : ℂ) * ((F.κ / (u ^ 2 + F.W s) : ℝ) : ℂ) * trace (Q * Q) := by
    have e := trace_ptrS (β := Fin n) ((R * siteHom (ι s) (Fin n) q * Rᴴ) * auxHom (ι s) (Fin n) Q)
    have e2 : ptrS ((R * siteHom (ι s) (Fin n) q * Rᴴ) * auxHom (ι s) (Fin n) Q)
        = trR (R * ((1 : Matrix (ι s) (ι s) ℂ) ⊗ₖ q) * Rᴴ) * Q := by
      rw [auxHom_apply, siteHom_apply, ← trR_mul_kron]; rfl
    rw [e2, h3', smul_mul_assoc, trace_smul, Fintype.card_fin, smul_eq_mul] at e
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
    rw [mul_assoc (n : ℂ), e, ← mul_assoc (n : ℂ), mul_inv_cancel₀ hn0, one_mul]
  rw [htr]
  have hsq := ntr_aux_sq F s y
  rw [← hQ, ← hq] at hsq
  unfold ntr at hsq
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hA : (Fintype.card (ι s) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hsq' : trace (Q * Q) = (Fintype.card (ι s) : ℂ) * ((F.γ s * chi q : ℝ) : ℂ) := by
    rw [← hsq, ← mul_assoc, mul_inv_cancel₀ hA, one_mul]
  rw [hsq', Fintype.card_fin]
  push_cast
  field_simp

/-! ### The two-site constant `g` -/

/-- Step (iii-a) of the proof of lem:charge-row with lem:lf-onesite (iii): the middle partial trace
of the conjugated current is `τ_0(R_{01} j_{12} R_{01}^*) = (i/W)[Z, 1 ⊗ q]`, `W = u² + W_s`. -/
theorem trMid_conj_cur [NeZero n] (S : Setting N n) {α : Type} [Fintype α] [DecidableEq α]
    (A : Rep S.𝔤 α) (κX c Ws : ℝ) (hW : 0 < Ws) (hZ : Zof A κX c * Zof A κX c = (Ws : ℂ) • 1)
    (u : ℝ)
    (hR2 : Complex.I • (emb23 S.h * (emb13 ((u : ℂ) • 1 + Complex.I • Zof A κX c)
        * emb12 ((u : ℂ) • 1 + Complex.I • Zof A κX c))
      - (emb13 ((u : ℂ) • 1 + Complex.I • Zof A κX c)
        * emb12 ((u : ℂ) • 1 + Complex.I • Zof A κX c)) * emb23 S.h)
      = emb12 ((u : ℂ) • 1 + Complex.I • Zof A κX c)
        - emb13 ((u : ℂ) • 1 + Complex.I • Zof A κX c))
    (y : Fin N → ℝ) :
    trMid (emb12 (Rof A κX c Ws u) * emb23 (ι := α) (curOf S y) * emb12 (Rof A κX c Ws u)ᴴ)
      = (Complex.I * ((u ^ 2 + Ws : ℝ)⁻¹ : ℂ))
        • (Zof A κX c * ((1 : Matrix α α ℂ) ⊗ₖ S.V.act y)
          - ((1 : Matrix α α ℂ) ⊗ₖ S.V.act y) * Zof A κX c) := by
  obtain ⟨eh, heh⟩ := lfOnesiteIII N n S α A κX c Ws hW hZ u hR2
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = Zof A κX c := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R, R = Rof A κX c Ws u := ⟨_, rfl⟩
  obtain ⟨q1, hq1⟩ : ∃ q1, q1 = (1 : Matrix α α ℂ) ⊗ₖ S.V.act y := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = emb23 (ι := α) S.h := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = ((u ^ 2 + Ws : ℝ)⁻¹ : ℂ) := ⟨_, rfl⟩
  rw [← hZd, ← hRd, ← hH, ← hw] at heh
  rw [← hZd, ← hRd, ← hq1, ← hw]
  have hJ : emb23 (ι := α) (curOf S y)
      = Complex.I • (H * emb13 (κ := Fin n) q1 - emb13 (κ := Fin n) q1 * H) := by
    unfold curOf
    rw [emb23_smul', emb23_sub', emb23_mul, emb23_mul, emb23_one_kron', ← hq1, ← hH]
  have hc1 := commute_emb12_emb13 (V := Fin n) R (S.V.act y)
  have hc2 := commute_emb12_emb13 (V := Fin n) Rᴴ (S.V.act y)
  rw [← hq1] at hc1 hc2
  have p1 : emb12 R * (H * emb13 (κ := Fin n) q1) * emb12 Rᴴ
      = emb12 R * H * emb12 Rᴴ * emb13 q1 := by
    rw [show emb12 R * (H * emb13 (κ := Fin n) q1) * emb12 Rᴴ
        = emb12 R * H * (emb13 q1 * emb12 Rᴴ) by simp only [Matrix.mul_assoc], ← hc2.eq]
    simp only [Matrix.mul_assoc]
  have p2 : emb12 R * (emb13 (κ := Fin n) q1 * H) * emb12 Rᴴ
      = emb13 q1 * (emb12 R * H * emb12 Rᴴ) := by
    rw [show emb12 R * (emb13 (κ := Fin n) q1 * H) * emb12 Rᴴ
        = (emb12 R * emb13 q1) * H * emb12 Rᴴ by simp only [Matrix.mul_assoc], hc1.eq]
    simp only [Matrix.mul_assoc]
  have e : emb12 R * (Complex.I • (H * emb13 (κ := Fin n) q1 - emb13 q1 * H)) * emb12 Rᴴ
      = Complex.I • (emb13 (κ := Fin n) 1 * (emb12 R * H * emb12 Rᴴ) * emb13 q1
        - emb13 q1 * (emb12 R * H * emb12 Rᴴ) * emb13 1) := by
    rw [emb13_one, Matrix.one_mul, Matrix.mul_one, mul_smul_comm, smul_mul_assoc, Matrix.mul_sub,
      Matrix.sub_mul, p1, p2]
  rw [hJ, e, trMid_smul, trMid_sub, trMid_emb13_mul_mul, trMid_emb13_mul_mul, heh]
  rw [Matrix.one_mul, Matrix.mul_one, Matrix.add_mul, Matrix.mul_add, smul_mul_assoc,
    smul_mul_assoc, mul_smul_comm, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
    add_sub_add_left_eq_sub, ← smul_sub, smul_smul]

/-- The two-site trace on `Aux ⊗ V ⊗ V` (proof of lem:charge-row (iii) with lem:lf-onesite (iii)):
`Tr(j R_{12}^* R_{13}^* (Q ⊗ 1 ⊗ 1) R_{13} R_{12}) = -(n u/W²) Tr(N²)`, `N = [Z, 1 ⊗ q]`. -/
theorem trace_triple [NeZero n] (S : Setting N n) {α : Type} [Fintype α] [DecidableEq α]
    (A : Rep S.𝔤 α) (κX c Ws : ℝ) (hW : 0 < Ws) (hZ : Zof A κX c * Zof A κX c = (Ws : ℂ) • 1)
    (u : ℝ)
    (hR2 : Complex.I • (emb23 S.h * (emb13 ((u : ℂ) • 1 + Complex.I • Zof A κX c)
        * emb12 ((u : ℂ) • 1 + Complex.I • Zof A κX c))
      - (emb13 ((u : ℂ) • 1 + Complex.I • Zof A κX c)
        * emb12 ((u : ℂ) • 1 + Complex.I • Zof A κX c)) * emb23 S.h)
      = emb12 ((u : ℂ) • 1 + Complex.I • Zof A κX c)
        - emb13 ((u : ℂ) • 1 + Complex.I • Zof A κX c))
    (y : Fin N → ℝ) :
    trace (emb23 (curOf S y) * ((emb12 (Rof A κX c Ws u)ᴴ * emb13 (Rof A κX c Ws u)ᴴ)
        * emb12 (A.act y ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))
        * (emb13 (Rof A κX c Ws u) * emb12 (Rof A κX c Ws u))))
      = -((n : ℂ) * ((u / (u ^ 2 + Ws) ^ 2 : ℝ) : ℂ))
        * trace ((Zof A κX c * ((1 : Matrix α α ℂ) ⊗ₖ S.V.act y)
            - ((1 : Matrix α α ℂ) ⊗ₖ S.V.act y) * Zof A κX c)
          * (Zof A κX c * ((1 : Matrix α α ℂ) ⊗ₖ S.V.act y)
            - ((1 : Matrix α α ℂ) ⊗ₖ S.V.act y) * Zof A κX c)) := by
  have := S.nonempty
  have hWu : 0 < u ^ 2 + Ws := by positivity
  have h3 := trMid_conj_cur S A κX c Ws hW hZ u hR2 y
  have hinv := (lfOnesite N n S α A κX c Ws hW hZ).2.2.2.2 y
  have hconj := conj_Rof A κX c Ws u hWu (A.act y ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))
  -- abbreviations
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = Zof A κX c := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R, R = Rof A κX c Ws u := ⟨_, rfl⟩
  obtain ⟨Qa, hQa⟩ : ∃ Qa, Qa = A.act y ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := ⟨_, rfl⟩
  obtain ⟨q1, hq1⟩ : ∃ q1, q1 = (1 : Matrix α α ℂ) ⊗ₖ S.V.act y := ⟨_, rfl⟩
  rw [← hZd] at h3 hinv hZ hconj
  rw [← hRd] at h3 hconj
  rw [← hQa] at hconj
  rw [← hq1] at h3
  rw [← hRd, ← hZd, ← hQa, ← hq1]
  rw [← hQa, ← hq1] at hinv
  have hR3 : emb13 (κ := Fin n) Rᴴ * emb13 Qa * emb13 R = emb13 (Rᴴ * Qa * R) := by
    rw [emb13_mul, emb13_mul]
  -- step 1: cyclicity
  have h1 : trace (emb23 (curOf S y) * ((emb12 Rᴴ * emb13 Rᴴ) * emb12 Qa * (emb13 R * emb12 R)))
      = trace ((emb12 R * emb23 (curOf S y) * emb12 Rᴴ) * emb13 (κ := Fin n) (Rᴴ * Qa * R)) := by
    rw [hQa, emb12_kron_one, ← hQa, ← hR3]
    rw [show emb23 (curOf S y) * ((emb12 Rᴴ * emb13 Rᴴ) * emb13 Qa * (emb13 R * emb12 R))
        = (emb23 (curOf S y) * emb12 Rᴴ * (emb13 Rᴴ * emb13 Qa * emb13 R)) * emb12 R by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  -- step 2: the partial trace over the middle factor
  have h2 : ∀ M : Matrix (α × Fin n × Fin n) (α × Fin n × Fin n) ℂ,
      trace (M * emb13 (κ := Fin n) (Rᴴ * Qa * R)) = (n : ℂ) * trace (trMid M * (Rᴴ * Qa * R)) := by
    intro M
    have e := trMid_emb13_mul_mul (κ := Fin n) (1 : Matrix (α × Fin n) (α × Fin n) ℂ) (Rᴴ * Qa * R) M
    rw [emb13_one, Matrix.one_mul, Matrix.one_mul] at e
    rw [trace_trMid, Fintype.card_fin, e]
  -- step 4: invariance, `[Z, 1 ⊗ q] = [Q ⊗ 1, Z]`
  have hN : Z * q1 - q1 * Z = Qa * Z - Z * Qa := by
    rw [Matrix.mul_add, Matrix.add_mul] at hinv
    rw [sub_eq_sub_iff_add_eq_add, add_comm (Z * q1)]
    rw [← sub_eq_zero] at hinv ⊢
    rw [← hinv]
  rw [h1, h2, h3, hconj, smul_mul_assoc, mul_smul_comm, trace_smul, trace_smul, smul_eq_mul,
    smul_eq_mul, hN, trace_sandwich_comm Z Qa Ws hZ u]
  generalize trace ((Qa * Z - Z * Qa) * (Qa * Z - Z * Qa)) = T
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast
  generalize (u : ℂ) ^ 2 + (Ws : ℂ) = X
  linear_combination ((n : ℂ) * (u : ℂ) * T * X⁻¹ ^ 2) * hI

lemma padL_self {d : ℕ} [NeZero d] (b : ℤ) (r : ℕ) (M : Matrix (Cfg d r) (Cfg d r) ℂ) :
    padL d b r 0 r M = M := by
  rw [padL_apply, Nat.cast_zero, add_zero, toMat_emb]

lemma card_rest_two (d : ℕ) :
    Fintype.card ({i : Fin 2 // i ≠ 0 ∧ i ≠ 1} → Fin d) = 1 := by
  have : IsEmpty {i : Fin 2 // i ≠ 0 ∧ i ≠ 1} := ⟨fun ⟨i, h1, h2⟩ => by fin_cases i <;> simp_all⟩
  rw [Fintype.card_fun, Fintype.card_eq_zero (α := {i : Fin 2 // i ≠ 0 ∧ i ≠ 1}), pow_zero]

/-- The two-site boundary row in terms of `Aux ⊗ V ⊗ V`. -/
lemma trace_site_Tb_two {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]
    (G : Gate α d) (M : Matrix α α ℂ) (h : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    trace (toCfg h * G.Tb M 1)
      = (Fintype.card α : ℂ)⁻¹ * trace (emb23 h * ((emb12 G.Rᴴ * emb13 G.Rᴴ)
        * emb12 (auxHom α (Fin d) M) * (emb13 G.R * emb12 G.R))) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h23 : th2 (α := α) (0 : Fin 2) 1 h01 (emb23 h) = siteHom α (Cfg d 2) (toCfg h) := by
    have e := th2_emb23 (α := α) (d := d) (r := 2) (o := 0) le_rfl 0 h
    rw [padL_self] at e
    exact e
  have hX : siteHom α (Cfg d 2) (toCfg h)
      * ((G.Ug)ᴴ * (auxHom α (Cfg d 2) M * siteHom α (Cfg d 2) 1) * G.Ug)
      = th2 (α := α) (0 : Fin 2) 1 h01 (emb23 h * ((emb12 G.Rᴴ * emb13 G.Rᴴ)
        * emb12 (auxHom α (Fin d) M) * (emb13 G.R * emb12 G.R))) := by
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, h23, th2_emb12, th2_emb12, th2_emb12,
      th2_emb13, th2_emb13, Gate.Ug_two, map_one, Matrix.mul_one, conjTranspose_mul, thA_aux]
    simp only [Gate.Rg, thA_conjTranspose, Matrix.mul_assoc]
  unfold Gate.Tb
  rw [Kpz.Rows.Finite.trace_mul_ptrA, hX]
  unfold th2
  rw [Kpz.Rows.Finite.trace_embA, card_rest_two, Nat.cast_one, one_mul]

/-- **`g = ⟨j_0, b_1⟩ = 2uκγ_sχ/W²`** (lem:charge-row (iii) with lem:lf-onesite (iii)),
with `W = u² + W_s`. -/
theorem lax_g [NeZero n] (F : LaxData S ι) (hF1 : F.R1) (hF2 : F.R2) {s : ℕ} (hs : 1 ≤ s)
    [Nonempty (ι s)] (u : ℝ) (y : Fin N → ℝ) :
    ((n : ℂ) ^ 2)⁻¹ * trace (((bondOf S).jcur2 (S.V.act y))ᴴ
        * (laxGate F hF1 s hs u).Tb ((F.aux s).act y) 1)
      = ((chi (S.V.act y) * (2 * u * F.κ * F.γ s / (u ^ 2 + F.W s) ^ 2) : ℝ) : ℂ) := by
  rw [Bond.jcur2_conjTranspose (S.V.act_herm y), jcur2_bondOf, trace_site_Tb_two, auxHom_apply]
  have ht := trace_triple S (F.aux s) F.κX (F.c s) (F.W s) (hF1 s hs).1 (hF1 s hs).2 u
    (hF2 s hs u) y
  have hsq := comm_site_charge_sq_lax F s y
  have hN : (F.Z s * ((1 : Matrix (ι s) (ι s) ℂ) ⊗ₖ S.V.act y)
      - ((1 : Matrix (ι s) (ι s) ℂ) ⊗ₖ S.V.act y) * F.Z s)ᴴ
      = -(F.Z s * ((1 : Matrix (ι s) (ι s) ℂ) ⊗ₖ S.V.act y)
        - ((1 : Matrix (ι s) (ι s) ℂ) ⊗ₖ S.V.act y) * F.Z s) := by
    have hZh : (F.Z s)ᴴ = F.Z s := Zof_herm (F.aux s) F.κX (F.c s)
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hZh, conjTranspose_kronecker,
      conjTranspose_one, S.V.act_herm]
    abel
  rw [hN, neg_mul, ntr_site_sq] at hsq
  have e : (laxGate F hF1 s hs u).R = Rof (F.aux s) F.κX (F.c s) (F.W s) u := rfl
  rw [e, ht]
  have hZ' : F.Z s = Zof (F.aux s) F.κX (F.c s) := rfl
  rw [← hZ']
  unfold ntr at hsq
  rw [Fintype.card_prod, Fintype.card_fin, trace_neg] at hsq
  have hA : (Fintype.card (ι s) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hT : trace ((F.Z s * ((1 : Matrix (ι s) (ι s) ℂ) ⊗ₖ S.V.act y)
        - ((1 : Matrix (ι s) (ι s) ℂ) ⊗ₖ S.V.act y) * F.Z s)
      * (F.Z s * ((1 : Matrix (ι s) (ι s) ℂ) ⊗ₖ S.V.act y)
        - ((1 : Matrix (ι s) (ι s) ℂ) ⊗ₖ S.V.act y) * F.Z s))
      = -((Fintype.card (ι s) : ℂ) * n * (((2 * F.κ * F.γ s : ℝ) : ℂ) * ((chi (S.V.act y) : ℝ) : ℂ))) := by
    push_cast at hsq ⊢
    field_simp at hsq
    linear_combination -hsq
  rw [hT]
  have hW : (((u : ℂ) ^ 2 + (F.W s : ℂ))) ≠ 0 := by
    have := lax_W_pos F hF1 hs u; exact_mod_cast this.ne'
  push_cast
  field_simp

/-- `|λ_s(u)| < 1` unless the coupling `κγ_s` vanishes: from `0 < κ ≤ 2W_s` (`kappa_le_two_W`,
from (R1)) and `u ≠ 0`, `0 < κ/(u² + W_s) < 2`. -/
lemma lax_lam_or (F : LaxData S ι) (hF1 : F.R1) {y : Fin N → ℝ} (hy : y ≠ 0) {s : ℕ}
    (hs : 1 ≤ s) {u : ℝ} (hu : u ≠ 0) :
    F.κ * F.γ s = 0 ∨ |laxLam F s u| < 1 := by
  by_cases h : F.κ * F.γ s = 0
  · exact Or.inl h
  right
  have hκ0 : F.κ ≠ 0 := left_ne_zero_of_mul h
  have hγ0 : F.γ s ≠ 0 := right_ne_zero_of_mul h
  have hκnn : 0 ≤ F.κ := by
    unfold LaxData.κ
    have := S.cV_pos; have := S.𝔤.Cadj_pos; positivity
  have hκp : 0 < F.κ := lt_of_le_of_ne hκnn (Ne.symm hκ0)
  have h2W := kappa_le_two_W F hF1 hy s hs hγ0
  have hWs := (hF1 s hs).1
  have hu2 : 0 < u ^ 2 := by positivity
  have hW : 0 < u ^ 2 + F.W s := by positivity
  unfold laxLam
  rw [abs_lt]
  constructor
  · have : F.κ / (u ^ 2 + F.W s) < 2 := by
      rw [div_lt_iff₀ hW]; linarith
    linarith
  · have : 0 < F.κ / (u ^ 2 + F.W s) := div_pos hκp hW
    linarith

/-- **The field `overlap` of `LFibre`** (proof of thm:floor, with the constants of
the proof of thm:lax-family): for `u ≠ 0` and every `k`,
`⟨x_k, T_{s,u}(k) e_k⟩ = Σ_m e^{-ikm}(ovj(m-1) - ovj(m))`, the series converging. -/
theorem lax_overlap [NeZero n] (F : LaxData S ι) (hF1 : F.R1) (hF2 : F.R2) {s : ℕ} (hs : 1 ≤ s)
    [Nonempty (ι s)] {y : Fin N → ℝ} (hy : y ≠ 0) (c : LConsts) (hκ : c.κ = F.κ)
    (hWc : c.W s = F.W s) (hγ : c.γ s = F.γ s) {u : ℝ} (hu : u ≠ 0) (k : ℝ) :
    HasSum (fun m : ℤ => Complex.exp (-(k : ℂ) * Complex.I) ^ m
        * (c.ovj s u (m - 1) - c.ovj s u m))
      ⟪(bondOf S).xk (S.V.act y) k, (laxGate F hF1 s hs u).Tf k (ek (S.V.act y) k)⟫_ℂ := by
  have hqH := S.V.act_herm y
  have hq0 := S.V.act_ne_zero S.cV_pos y hy
  have hchi := chi_pos hqH hq0
  have hg := lax_g F hF1 hF2 hs u y
  have hW := lax_W_pos F hF1 hs u
  have hsm : ((n : ℂ) ^ 2)⁻¹ * trace (((bondOf S).jcur2 (S.V.act y))ᴴ
        * (laxGate F hF1 s hs u).Tb ((F.aux s).act y) 1) = 0
      ∨ ‖((laxLam F s u : ℝ) : ℂ)‖ < 1 := by
    rcases lax_lam_or F hF1 hy hs hu with h | h
    · left
      rw [hg, show 2 * u * F.κ * F.γ s = 2 * u * (F.κ * F.γ s) by ring, h]
      simp
    · right
      rwa [Complex.norm_real, Real.norm_eq_abs]
  have h := (laxGate F hF1 s hs u).hasSum_overlap_fib (bondOf S) (chargeGate_lax F hF1 hs u y)
    (bondOf_conserves S y hy) hqH hq0 (S.V.trace_act y) hsm k
  rw [hg] at h
  convert h using 2 with m
  have hterm : ∀ j : ℤ, c.ovj s u j = ((chi (S.V.act y) : ℝ) : ℂ)⁻¹
      * Gate.ovG ((laxLam F s u : ℝ) : ℂ)
        ((chi (S.V.act y) * (2 * u * F.κ * F.γ s / (u ^ 2 + F.W s) ^ 2) : ℝ) : ℂ) j := by
    intro j
    have hc0 : ((chi (S.V.act y) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hchi.ne'
    unfold LConsts.ovj Gate.ovG LConsts.Wu laxLam
    rw [hκ, hWc, hγ]
    split_ifs
    · push_cast
      field_simp
    · simp
  rw [hterm, hterm, ← mul_sub]

end Lax

end Kpz.Rows
