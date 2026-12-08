import Kpz.LaxFamily.FreshDefs
import Kpz.LaxFamily.OneSite

/-!
# Fresh registers for every two-eigenvalue Lax family: proofs

* `lfFresh : LfFresh`: the formula `τ_site(R(0)^*(1 ⊗ Y)R(0)) = (κ_X² C_adj/(2W_s)) Σ_e
  τ_V(D^e Y) T^e` for traceless `Y` (lem:wedge-fresh, for an arbitrary family) and the
  bound `p_s ≤ κ²γ_s/W_s²` (Bessel's inequality for the `D^e`).
* `lfFresh_attained`: the bound is attained at `Y = D^e`.
* `lfFresh_spectators`, `lfFresh_spectators_attained`: `Φ_s ⊗ id` has the same norm on the
  operators on `V ⊗ 𝒮` with vanishing partial trace over `V`, for every finite set `𝒮` of
  spectator states.
* `lfFreshR7 : LfFreshR7`: (R7) follows from (R1) and (R8).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker

namespace Kpz.LaxFamily

section Split

variable {N n : ℕ} {S : Setting N n} {α : Type*} [Fintype α] [DecidableEq α] (A : Rep S.𝔤 α)

lemma comm_Xof_one_kron (Y : Matrix (Fin n) (Fin n) ℂ) :
    Xof A * ((1 : Matrix α α ℂ) ⊗ₖ Y) - ((1 : Matrix α α ℂ) ⊗ₖ Y) * Xof A
      = ∑ c, A.T c ⊗ₖ (S.V.T c * Y - Y * S.V.T c) := by
  unfold Xof
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro b _
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul, kron_sub]

/-- `τ_site [X, Σ_c T^c ⊗ K_c] = Σ_{b,c} τ_V(D^b K_c) [T^b, T^c]`. -/
lemma trR_comm_Xof_sum (K : Fin N → Matrix (Fin n) (Fin n) ℂ) :
    trR (Xof A * (∑ c, A.T c ⊗ₖ K c) - (∑ c, A.T c ⊗ₖ K c) * Xof A)
      = ∑ b, ∑ c, ntr (S.V.T b * K c) • (A.T b * A.T c - A.T c * A.T b) := by
  have h1 : trR (Xof A * (∑ c, A.T c ⊗ₖ K c))
      = ∑ b, ∑ c, ntr (S.V.T b * K c) • (A.T b * A.T c) := by
    unfold Xof
    simp_rw [Finset.sum_mul, Finset.mul_sum, trR_sum, trR_kron_mul_kron]
  have h2 : trR ((∑ c, A.T c ⊗ₖ K c) * Xof A)
      = ∑ b, ∑ c, ntr (S.V.T b * K c) • (A.T c * A.T b) := by
    unfold Xof
    simp_rw [Finset.sum_mul, Finset.mul_sum, trR_sum, trR_kron_mul_kron]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    rw [ntr_mul_comm]
  rw [trR_sub, h1, h2, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro b _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro c _
  rw [smul_sub]

/-- `τ_V(D^b [D^c, Y]) = i Σ_e f_{bce} τ_V(D^e Y)`. -/
lemma ntr_D_comm (Y : Matrix (Fin n) (Fin n) ℂ) (b c : Fin N) :
    ntr (S.V.T b * (S.V.T c * Y - Y * S.V.T c))
      = Complex.I * ∑ e, (S.𝔤.f b c e : ℂ) * ntr (S.V.T e * Y) := by
  have h1 : ntr (S.V.T b * (S.V.T c * Y - Y * S.V.T c))
      = ntr ((S.V.T b * S.V.T c - S.V.T c * S.V.T b) * Y) := by
    rw [mul_sub, sub_mul, ntr_sub, ntr_sub, ← mul_assoc, ← mul_assoc,
      ntr_mul_comm (S.V.T b * Y) (S.V.T c), ← mul_assoc]
  rw [h1, S.V.comm, smul_mul_assoc, ntr_smul, Finset.sum_mul, ntr_sum]
  congr 1
  apply Finset.sum_congr rfl; intro e _
  rw [smul_mul_assoc, ntr_smul]

/-- `τ_site [X, [X, 1 ⊗ Y]] = -C_adj Σ_e τ_V(D^e Y) T^e`. -/
lemma trR_double_comm_one (Y : Matrix (Fin n) (Fin n) ℂ) :
    trR (Xof A * (Xof A * ((1 : Matrix α α ℂ) ⊗ₖ Y) - ((1 : Matrix α α ℂ) ⊗ₖ Y) * Xof A)
      - (Xof A * ((1 : Matrix α α ℂ) ⊗ₖ Y) - ((1 : Matrix α α ℂ) ⊗ₖ Y) * Xof A) * Xof A)
      = -((S.𝔤.Cadj : ℂ) • ∑ e, ntr (S.V.T e * Y) • A.T e) := by
  rw [comm_Xof_one_kron, trR_comm_Xof_sum]
  simp_rw [ntr_D_comm]
  have h : ∀ b c, (Complex.I * ∑ e, (S.𝔤.f b c e : ℂ) * ntr (S.V.T e * Y))
      • (A.T b * A.T c - A.T c * A.T b)
      = ∑ e, (Complex.I * ntr (S.V.T e * Y)) • ((S.𝔤.f b c e : ℂ) • (A.T b * A.T c - A.T c * A.T b)) := by
    intro b c
    rw [Finset.mul_sum, Finset.sum_smul]
    apply Finset.sum_congr rfl; intro e _
    rw [smul_smul]; congr 1; ring
  simp_rw [h]
  have h3 : ∀ G : Fin N → Fin N → Fin N → Matrix α α ℂ,
      ∑ b, ∑ c, ∑ e, G b c e = ∑ e, ∑ b, ∑ c, G b c e := by
    intro G
    calc ∑ b, ∑ c, ∑ e, G b c e = ∑ b, ∑ e, ∑ c, G b c e :=
          Finset.sum_congr rfl (fun b _ => Finset.sum_comm)
      _ = ∑ e, ∑ b, ∑ c, G b c e := Finset.sum_comm
  rw [h3]
  simp_rw [← Finset.smul_sum, A.sum_f_comm, smul_smul, Finset.smul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro e _
  rw [smul_smul (S.𝔤.Cadj : ℂ), ← neg_smul]
  congr 1
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (ntr (S.V.T e * Y) * (S.𝔤.Cadj : ℂ)) * hI

/-- `τ_site(Z [Z, [Z, 1 ⊗ Y]]) = -κ_X² C_adj Σ_e τ_V(D^e Y) T^e` (the double commutator). -/
lemma trR_Zof_double_comm_one (κX c : ℝ) (Y : Matrix (Fin n) (Fin n) ℂ) :
    trR (Zof A κX c * (Zof A κX c * ((1 : Matrix α α ℂ) ⊗ₖ Y) - ((1 : Matrix α α ℂ) ⊗ₖ Y) * Zof A κX c)
      - (Zof A κX c * ((1 : Matrix α α ℂ) ⊗ₖ Y) - ((1 : Matrix α α ℂ) ⊗ₖ Y) * Zof A κX c)
        * Zof A κX c)
      = -(((κX ^ 2 * S.𝔤.Cadj : ℝ) : ℂ) • ∑ e, ntr (S.V.T e * Y) • A.T e) := by
  rw [Zof_comm A κX c ((1 : Matrix α α ℂ) ⊗ₖ Y), Zof_comm, mul_smul_comm, smul_mul_assoc,
    ← smul_sub, trR_smul, trR_smul, trR_double_comm_one, smul_smul, smul_neg, smul_smul]
  congr 2
  push_cast; ring

/-- The fresh-register formula (lem:wedge-fresh, for an arbitrary family). -/
lemma fresh_formula (κX c Ws : ℝ) (hW : 0 < Ws) (hZ : Zof A κX c * Zof A κX c = (Ws : ℂ) • 1)
    (Y : Matrix (Fin n) (Fin n) ℂ) (hY : trace Y = 0) :
    trR ((Rof A κX c Ws 0)ᴴ * ((1 : Matrix α α ℂ) ⊗ₖ Y) * Rof A κX c Ws 0)
      = ((κX ^ 2 * S.𝔤.Cadj / (2 * Ws) : ℝ) : ℂ) • ∑ e, ntr (S.V.T e * Y) • A.T e := by
  have hW0 : 0 < (0 : ℝ) ^ 2 + Ws := by positivity
  rw [conj_Rof A κX c Ws 0 hW0, sandwich _ _ 0 Ws hZ, trR_smul, trR_sub, trR_add, trR_smul,
    trR_smul, trR_smul, trR_kron, ntr_eq_zero_of_trace _ hY, zero_smul, smul_zero,
    trR_Zof_double_comm_one]
  simp only [Complex.ofReal_zero, mul_zero, zero_smul, zero_add, smul_neg, sub_neg_eq_add,
    smul_smul]
  congr 1
  have hne : (Ws : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  push_cast
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  field_simp

/-- `τ((Σ_e v_e T^e)^* Σ_e v_e T^e) = c Σ_e |v_e|²`. -/
lemma ntr_lc_sq (v : Fin N → ℂ) :
    ntr ((A.lc v)ᴴ * A.lc v) = (A.cT : ℂ) * ∑ e, star (v e) * v e := by
  rw [Rep.lc_apply, conjTranspose_sum, Finset.sum_mul, ntr_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro e _
  rw [Finset.mul_sum, ntr_sum, Finset.sum_eq_single e]
  · rw [conjTranspose_smul, A.herm, smul_mul_smul_comm, ntr_smul, A.trace_orth, if_pos rfl]
    ring
  · intro e' _ he'
    rw [conjTranspose_smul, A.herm, smul_mul_smul_comm, ntr_smul, A.trace_orth, if_neg (Ne.symm he'),
      mul_zero]
  · simp

end Split

/-! ### Bessel's inequality for the site generators -/

section Bessel

variable {N n : ℕ} (S : Setting N n)

lemma ntr_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    ntr Mᴴ = star (ntr M) := by
  unfold ntr
  rw [trace_conjTranspose, star_mul', star_inv₀, star_natCast]

lemma star_mul_self_re (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re]

/-- Bessel: `Σ_e |τ_V(D^e Y)|² ≤ c_V τ(Y^*Y)`. -/
lemma bessel_site (Y : Matrix (Fin n) (Fin n) ℂ) :
    ∑ e, ‖ntr (S.V.T e * Y)‖ ^ 2 ≤ S.V.cT * (ntr (Yᴴ * Y)).re := by
  set v : Fin N → ℂ := fun e => ntr (S.V.T e * Y) with hv
  set L := S.V.lc v with hL
  have hc := S.cV_pos
  set t : ℝ := (S.V.cT)⁻¹ with ht
  set σ : ℂ := ∑ e, star (v e) * v e with hσ
  have hYL : ntr (Yᴴ * L) = σ := by
    rw [hL, Rep.lc_apply, Finset.mul_sum, ntr_sum, hσ]
    apply Finset.sum_congr rfl; intro e _
    rw [mul_smul_comm, ntr_smul]
    have : ntr (Yᴴ * S.V.T e) = star (v e) := by
      rw [hv, ← ntr_conjTranspose, conjTranspose_mul, S.V.herm]
    rw [this, mul_comm]
  have hLY : ntr (Lᴴ * Y) = σ := by
    rw [hL, Rep.lc_apply, conjTranspose_sum, Finset.sum_mul, ntr_sum, hσ]
    apply Finset.sum_congr rfl; intro e _
    rw [conjTranspose_smul, S.V.herm, smul_mul_assoc, ntr_smul]
  have hLL : ntr (Lᴴ * L) = (S.V.cT : ℂ) * σ := ntr_lc_sq S.V v
  have hP := re_ntr_conjTranspose_mul_self_nonneg (Y - (t : ℂ) • L)
  have hexp : ntr ((Y - (t : ℂ) • L)ᴴ * (Y - (t : ℂ) • L))
      = ntr (Yᴴ * Y) - (t : ℂ) * ntr (Yᴴ * L) - (t : ℂ) * ntr (Lᴴ * Y)
        + (t : ℂ) ^ 2 * ntr (Lᴴ * L) := by
    rw [conjTranspose_sub, conjTranspose_smul]
    simp only [Complex.star_def, Complex.conj_ofReal, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, ntr_sub, ntr_smul]
    ring
  rw [hexp, hYL, hLY, hLL] at hP
  have hσre : σ.re = ∑ e, ‖v e‖ ^ 2 := by
    rw [hσ, Complex.re_sum]
    exact Finset.sum_congr rfl fun e _ => star_mul_self_re (v e)
  have htc : t * S.V.cT = 1 := by rw [ht]; field_simp
  have key : (ntr (Yᴴ * Y) - (t : ℂ) * σ - (t : ℂ) * σ + (t : ℂ) ^ 2 * ((S.V.cT : ℂ) * σ))
      = ntr (Yᴴ * Y) - (t : ℂ) * σ := by
    have : (t : ℂ) * (S.V.cT : ℂ) = 1 := by exact_mod_cast htc
    linear_combination ((t : ℂ) * σ) * this
  rw [key, Complex.sub_re, Complex.re_ofReal_mul, hσre] at hP
  have : ∑ e, ‖v e‖ ^ 2 = S.V.cT * (t * ∑ e, ‖v e‖ ^ 2) := by
    rw [← mul_assoc, mul_comm S.V.cT t, htc, one_mul]
  rw [this]
  exact mul_le_mul_of_nonneg_left (by linarith) hc.le

lemma Setting.N_pos (S : Setting N n) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    have h2 := S.two_le
    obtain ⟨z, hz⟩ := S.V.irred (Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ 1)
      (fun b => Fin.elim0 b)
    have := congrFun (congrFun hz ⟨0, by omega⟩) ⟨1, by omega⟩
    simp [Fin.ext_iff] at this
  · exact h

lemma Rep.cT_nonneg' {α : Type*} [Fintype α] [DecidableEq α] (A : Rep S.𝔤 α) : 0 ≤ A.cT := by
  have b0 : Fin N := ⟨0, S.N_pos⟩
  have h := A.trace_orth b0 b0
  rw [if_pos rfl] at h
  have h2 := re_ntr_conjTranspose_mul_self_nonneg (A.T b0)
  rw [A.herm, h, Complex.ofReal_re] at h2
  exact h2

end Bessel

/-- **The fresh-register map of a two-eigenvalue Lax family** (lem:wedge-fresh). -/
theorem lfFresh : LfFresh := by
  intro N n S α _ _ A κX c Ws hW hZ Y hY
  have hform := fresh_formula A κX c Ws hW hZ Y hY
  refine ⟨hform, ?_⟩
  rw [hform]
  set v : Fin N → ℂ := fun e => ntr (S.V.T e * Y) with hv
  set β : ℝ := κX ^ 2 * S.𝔤.Cadj / (2 * Ws) with hβ
  have hlc : ∑ e, ntr (S.V.T e * Y) • A.T e = A.lc v := rfl
  have hsb : star (β : ℂ) = (β : ℂ) := Complex.conj_ofReal β
  rw [hlc, conjTranspose_smul, hsb, smul_mul_smul_comm, ntr_smul, ntr_lc_sq]
  have hσre : (∑ e, star (v e) * v e).re = ∑ e, ‖v e‖ ^ 2 := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun e _ => star_mul_self_re (v e)
  have e1 : ((β : ℂ) * β * ((A.cT : ℂ) * ∑ e, star (v e) * v e)).re
      = β ^ 2 * A.cT * ∑ e, ‖v e‖ ^ 2 := by
    rw [show (β : ℂ) * β * ((A.cT : ℂ) * ∑ e, star (v e) * v e)
        = ((β ^ 2 * A.cT : ℝ) : ℂ) * ∑ e, star (v e) * v e by push_cast; ring,
      Complex.re_ofReal_mul, hσre]
  rw [e1]
  have hB := bessel_site S Y
  have hcA := Rep.cT_nonneg' S A
  have hcV := S.cV_pos
  calc β ^ 2 * A.cT * ∑ e, ‖v e‖ ^ 2 ≤ β ^ 2 * A.cT * (S.V.cT * (ntr (Yᴴ * Y)).re) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
    _ = (κX ^ 2 * S.V.cT * S.𝔤.Cadj / 2) ^ 2 * (A.cT / S.V.cT) / Ws ^ 2 * (ntr (Yᴴ * Y)).re := by
        rw [hβ]; field_simp

section Spectators

variable {N n : ℕ} {S : Setting N n} {α σ : Type} [Fintype α] [DecidableEq α] [Fintype σ]
  [DecidableEq σ]

lemma re_ntr_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    (ntr (Mᴴ * M)).re = (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  unfold ntr
  rw [show ((Fintype.card ι : ℂ))⁻¹ = (((Fintype.card ι : ℝ))⁻¹ : ℝ) by push_cast; rfl,
    Complex.re_ofReal_mul]
  congr 1
  have h : (trace (Mᴴ * M)).re = ∑ j, ∑ i, ‖M i j‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
      star_mul_self_re]
  rw [h, Finset.sum_comm]

/-- The block `Y_{ττ'}` of an operator `Y` on `ℂ^ι ⊗ 𝒮`. -/
def specBlock {ι : Type*} (Y : Matrix (ι × σ) (ι × σ) ℂ) (τ τ' : σ) : Matrix ι ι ℂ :=
  Matrix.of fun x x' => Y (x, τ) (x', τ')

lemma sum4_comm {β γ δ ε : Type*} [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
    (f : β → γ → δ → ε → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ d, ∑ a, ∑ c, f a b c d :=
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ a, ∑ c, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ b, ∑ a, ∑ d, ∑ c, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ d, ∑ a, ∑ c, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The normalized Hilbert–Schmidt norm on `ℂ^ι ⊗ 𝒮`, block by block. -/
lemma re_ntr_sq_blocks {ι : Type*} [Fintype ι] [DecidableEq ι] (Y : Matrix (ι × σ) (ι × σ) ℂ) :
    (ntr (Yᴴ * Y)).re =
      (Fintype.card σ : ℝ)⁻¹ * ∑ τ, ∑ τ', (ntr ((specBlock Y τ τ')ᴴ * specBlock Y τ τ')).re := by
  simp only [re_ntr_sq, Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type]
  rw [sum4_comm (fun i τ i' τ' => ‖Y (i, τ) (i', τ')‖ ^ 2)]
  simp only [specBlock, Matrix.of_apply, ← Finset.mul_sum]
  ring

lemma specBlock_kron_one {ι : Type*} (M : Matrix ι ι ℂ) (τ τ' : σ) :
    specBlock (M ⊗ₖ (1 : Matrix σ σ ℂ)) τ τ' = if τ = τ' then M else 0 := by
  ext x x'
  by_cases h : τ = τ' <;> simp [specBlock, h]

lemma conjTranspose_emb12 {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    (R : Matrix (α × Fin n) (α × Fin n) ℂ) :
    (emb12 (κ' := κ') R)ᴴ = emb12 Rᴴ := by
  ext i j
  simp only [conjTranspose_apply, emb12, of_apply, star_mul']
  by_cases h : j.2.2 = i.2.2
  · simp [h]
  · simp [h, Ne.symm h]

lemma conj_emb_apply (R : Matrix (α × Fin n) (α × Fin n) ℂ) (Y : Matrix (Fin n × σ) (Fin n × σ) ℂ)
    (a a' : α) (x x' : Fin n) (τ τ' : σ) :
    ((emb12 (κ' := σ) R)ᴴ * emb23 (ι := α) Y * emb12 R :
        Matrix (α × Fin n × σ) (α × Fin n × σ) ℂ) (a, x, τ) (a', x', τ') =
      (Rᴴ * ((1 : Matrix α α ℂ) ⊗ₖ specBlock Y τ τ') * R) (a, x) (a', x') := by
  rw [conjTranspose_emb12]
  simp only [Matrix.mul_apply, emb12, emb23, Matrix.of_apply, Matrix.kronecker_apply,
    Matrix.one_apply, specBlock, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun y' _ => ?_
  rw [Finset.sum_eq_single τ' (fun ρ _ hρ => by simp [hρ]) (by simp)]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single τ (fun ρ _ hρ => by simp [Ne.symm hρ]) (by simp)]
  simp

/-- `Φ ⊗ id` acts block by block: `((Φ ⊗ id)(Y))_{ττ'} = Φ(Y_{ττ'})`, with
`(Φ ⊗ id)(Y) = τ_site((R ⊗ 1_𝒮)^*(1 ⊗ Y)(R ⊗ 1_𝒮))`. -/
lemma specBlock_trMid (R : Matrix (α × Fin n) (α × Fin n) ℂ)
    (Y : Matrix (Fin n × σ) (Fin n × σ) ℂ) (τ τ' : σ) :
    specBlock (trMid ((emb12 (κ' := σ) R)ᴴ * emb23 (ι := α) Y * emb12 R)) τ τ' =
      trR (Rᴴ * ((1 : Matrix α α ℂ) ⊗ₖ specBlock Y τ τ') * R) := by
  ext a a'
  simp only [specBlock, trMid, trR, Matrix.of_apply, conj_emb_apply]

/-- **The fresh-register map with spectators** (lem:lf-fresh): `Φ_s ⊗ id` has squared norm at most
`p_s = κ²γ_s/W_s²` on the operators on `V ⊗ 𝒮` with vanishing partial trace over `V`. -/
theorem lfFresh_spectators (A : Rep S.𝔤 α) (κX c Ws : ℝ) (hW : 0 < Ws)
    (hZ : Zof A κX c * Zof A κX c = (Ws : ℂ) • 1) (Y : Matrix (Fin n × σ) (Fin n × σ) ℂ)
    (hY : ∀ τ τ', ∑ x, Y (x, τ) (x, τ') = 0) :
    (ntr ((trMid ((emb12 (κ' := σ) (Rof A κX c Ws 0))ᴴ * emb23 (ι := α) Y
          * emb12 (Rof A κX c Ws 0)))ᴴ
        * trMid ((emb12 (κ' := σ) (Rof A κX c Ws 0))ᴴ * emb23 (ι := α) Y
          * emb12 (Rof A κX c Ws 0)))).re
      ≤ (κX ^ 2 * S.V.cT * S.𝔤.Cadj / 2) ^ 2 * (A.cT / S.V.cT) / Ws ^ 2 * (ntr (Yᴴ * Y)).re := by
  have hσ : (0 : ℝ) ≤ (Fintype.card σ : ℝ)⁻¹ := by positivity
  rw [re_ntr_sq_blocks Y, re_ntr_sq_blocks]
  simp only [specBlock_trMid]
  calc _ ≤ (Fintype.card σ : ℝ)⁻¹ * ∑ τ, ∑ τ',
          (κX ^ 2 * S.V.cT * S.𝔤.Cadj / 2) ^ 2 * (A.cT / S.V.cT) / Ws ^ 2
            * (ntr ((specBlock Y τ τ')ᴴ * specBlock Y τ τ')).re :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun τ' _ =>
          (lfFresh N n S α A κX c Ws hW hZ (specBlock Y τ τ') (by
            rw [Matrix.trace]; exact hY τ τ')).2) hσ
    _ = _ := by simp only [← Finset.mul_sum]; ring

/-- The bound of lem:lf-fresh is attained at `Y = D^e`. -/
theorem lfFresh_attained (A : Rep S.𝔤 α) (κX c Ws : ℝ) (hW : 0 < Ws)
    (hZ : Zof A κX c * Zof A κX c = (Ws : ℂ) • 1) (e : Fin N) :
    (ntr ((trR ((Rof A κX c Ws 0)ᴴ * ((1 : Matrix α α ℂ) ⊗ₖ S.V.T e) * Rof A κX c Ws 0))ᴴ
        * trR ((Rof A κX c Ws 0)ᴴ * ((1 : Matrix α α ℂ) ⊗ₖ S.V.T e) * Rof A κX c Ws 0))).re
      = (κX ^ 2 * S.V.cT * S.𝔤.Cadj / 2) ^ 2 * (A.cT / S.V.cT) / Ws ^ 2
        * (ntr ((S.V.T e)ᴴ * S.V.T e)).re := by
  rw [fresh_formula A κX c Ws hW hZ _ (S.V.trace_T e)]
  have hs : ∑ e', ntr (S.V.T e' * S.V.T e) • A.T e' = (S.V.cT : ℂ) • A.T e := by
    rw [Finset.sum_eq_single e (fun e' _ he' => by rw [S.V.trace_orth]; simp [he'])
      (by simp), S.V.trace_orth]
    simp
  set β : ℝ := κX ^ 2 * S.𝔤.Cadj / (2 * Ws) with hβ
  rw [hs, smul_smul, S.V.herm, S.V.trace_orth, conjTranspose_smul, A.herm, smul_mul_smul_comm,
    ntr_smul, A.trace_orth]
  simp only [↓reduceIte]
  have hstar : star ((β : ℂ) * (S.V.cT : ℂ)) = (β : ℂ) * (S.V.cT : ℂ) := by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
  rw [hstar, show (β : ℂ) * S.V.cT * (β * S.V.cT) * A.cT = (((β * S.V.cT) ^ 2 * A.cT : ℝ) : ℂ) by
    push_cast; ring, Complex.ofReal_re, Complex.ofReal_re]
  have hcV := S.cV_pos
  rw [hβ]
  field_simp

/-- The bound of `lfFresh_spectators` is attained at `Y = D^e ⊗ 1_𝒮`, so `Φ_s ⊗ id` has the
same norm as `Φ_s`. -/
theorem lfFresh_spectators_attained (A : Rep S.𝔤 α) (κX c Ws : ℝ) (hW : 0 < Ws)
    (hZ : Zof A κX c * Zof A κX c = (Ws : ℂ) • 1) (e : Fin N) :
    (ntr ((trMid ((emb12 (κ' := σ) (Rof A κX c Ws 0))ᴴ
            * emb23 (ι := α) (S.V.T e ⊗ₖ (1 : Matrix σ σ ℂ)) * emb12 (Rof A κX c Ws 0)))ᴴ
        * trMid ((emb12 (κ' := σ) (Rof A κX c Ws 0))ᴴ
            * emb23 (ι := α) (S.V.T e ⊗ₖ (1 : Matrix σ σ ℂ)) * emb12 (Rof A κX c Ws 0)))).re
      = (κX ^ 2 * S.V.cT * S.𝔤.Cadj / 2) ^ 2 * (A.cT / S.V.cT) / Ws ^ 2
        * (ntr ((S.V.T e ⊗ₖ (1 : Matrix σ σ ℂ))ᴴ * (S.V.T e ⊗ₖ (1 : Matrix σ σ ℂ)))).re := by
  rw [re_ntr_sq_blocks (S.V.T e ⊗ₖ (1 : Matrix σ σ ℂ)), re_ntr_sq_blocks]
  simp only [specBlock_trMid]
  rw [mul_left_comm _ (Fintype.card σ : ℝ)⁻¹]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ' _ => ?_
  rw [specBlock_kron_one]
  split_ifs
  · exact lfFresh_attained A κX c Ws hW hZ e
  · simp [trR_zero, ntr]

end Spectators

/-- (R8) gives `κ²γ_s/W_s² ≤ C_fr s^{-2}` for all `s ≥ 1`. -/
lemma r8_bound (κ σ Γ C : ℝ) (W γ : ℕ → ℝ) (hσ : 0 < σ) (hΓ : 0 < Γ)
    (hR : ∀ s : ℕ, 1 ≤ s → |W s - σ ^ 2 * (s : ℝ) ^ 2| ≤ C * s ∧ |γ s - Γ * (s : ℝ) ^ 2| ≤ C * s) :
    ∃ Cfr : ℝ, ∀ s : ℕ, 1 ≤ s → κ ^ 2 * γ s / W s ^ 2 ≤ Cfr / (s : ℝ) ^ 2 := by
  set s1 : ℕ := ⌈2 * |C| / σ ^ 2⌉₊ with hs1
  set g : ℕ → ℝ := fun t => κ ^ 2 * γ t * (t : ℝ) ^ 2 / W t ^ 2 with hg
  refine ⟨4 * κ ^ 2 * (Γ + |C|) / σ ^ 4 + ∑ t ∈ Finset.range (s1 + 1), |g t|, fun s hs => ?_⟩
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hA : 0 ≤ 4 * κ ^ 2 * (Γ + |C|) / σ ^ 4 := by positivity
  have hB : 0 ≤ ∑ t ∈ Finset.range (s1 + 1), |g t| := Finset.sum_nonneg fun t _ => abs_nonneg _
  rw [le_div_iff₀ (by positivity)]
  have hgs : κ ^ 2 * γ s / W s ^ 2 * (s : ℝ) ^ 2 = g s := by rw [hg]; ring
  rw [hgs]
  rcases Nat.lt_or_ge s1 s with hlt | hle
  · -- large `s`: `W_s ≥ σ²s²/2` and `γ_s ≤ (Γ + |C|)s²`
    have hsσ : 2 * |C| ≤ σ ^ 2 * s := by
      have h1 : 2 * |C| / σ ^ 2 ≤ s1 := Nat.le_ceil _
      have h2 : (s1 : ℝ) ≤ s := by exact_mod_cast hlt.le
      have h3 := h1.trans h2
      rw [div_le_iff₀ (by positivity)] at h3
      linarith
    obtain ⟨hW, hγ⟩ := hR s hs
    have hCs : |C| * s ≤ σ ^ 2 * (s : ℝ) ^ 2 / 2 := by nlinarith
    have hC1 : C * s ≤ |C| * s := mul_le_mul_of_nonneg_right (le_abs_self C) hs0.le
    have hWl : σ ^ 2 * (s : ℝ) ^ 2 / 2 ≤ W s := by
      have := (abs_le.mp hW).1; linarith
    have hγu : γ s ≤ (Γ + |C|) * (s : ℝ) ^ 2 := by
      have := (abs_le.mp hγ).2
      have hss : (s : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
      have : |C| * s ≤ |C| * (s : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hss (abs_nonneg C)
      nlinarith
    have hW2 : σ ^ 4 * (s : ℝ) ^ 4 / 4 ≤ W s ^ 2 := by
      have h0 : 0 ≤ σ ^ 2 * (s : ℝ) ^ 2 / 2 := by positivity
      have := pow_le_pow_left₀ h0 hWl 2
      calc σ ^ 4 * (s : ℝ) ^ 4 / 4 = (σ ^ 2 * (s : ℝ) ^ 2 / 2) ^ 2 := by ring
        _ ≤ W s ^ 2 := this
    have hpos : 0 < σ ^ 4 * (s : ℝ) ^ 4 / 4 := by positivity
    have hg1 : g s ≤ κ ^ 2 * ((Γ + |C|) * (s : ℝ) ^ 2) * (s : ℝ) ^ 2 / W s ^ 2 := by
      rw [hg]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      have := mul_le_mul_of_nonneg_left hγu (sq_nonneg κ)
      nlinarith [sq_nonneg (s : ℝ)]
    have hg2 : κ ^ 2 * ((Γ + |C|) * (s : ℝ) ^ 2) * (s : ℝ) ^ 2 / W s ^ 2
        ≤ κ ^ 2 * ((Γ + |C|) * (s : ℝ) ^ 2) * (s : ℝ) ^ 2 / (σ ^ 4 * (s : ℝ) ^ 4 / 4) :=
      div_le_div_of_nonneg_left (by positivity) hpos hW2
    have hg3 : κ ^ 2 * ((Γ + |C|) * (s : ℝ) ^ 2) * (s : ℝ) ^ 2 / (σ ^ 4 * (s : ℝ) ^ 4 / 4)
        = 4 * κ ^ 2 * (Γ + |C|) / σ ^ 4 := by
      field_simp
    linarith
  · -- small `s`
    have hmem : s ∈ Finset.range (s1 + 1) := Finset.mem_range.mpr (by omega)
    have := Finset.single_le_sum (f := fun t => |g t|) (fun t _ => abs_nonneg _) hmem
    have := le_abs_self (g s)
    linarith

/-- **(R7) follows from (R1) and (R8).** -/
theorem lfFreshR7 : LfFreshR7 := by
  intro N n S ι _ _ F h1 h8
  obtain ⟨σ, Γ, C, hσ, hΓ, hR⟩ := h8
  obtain ⟨Cfr, hCfr⟩ := r8_bound F.κ σ Γ C F.W F.γ hσ hΓ hR
  refine ⟨Cfr, fun s hs Y hY => ?_⟩
  obtain ⟨hW, hZ⟩ := h1 s hs
  have hb := (lfFresh N n S (ι s) (F.aux s) F.κX (F.c s) (F.W s) hW hZ Y hY).2
  have hY0 := re_ntr_conjTranspose_mul_self_nonneg Y
  calc _ ≤ (F.κX ^ 2 * S.V.cT * S.𝔤.Cadj / 2) ^ 2 * ((F.aux s).cT / S.V.cT) / F.W s ^ 2
        * (ntr (Yᴴ * Y)).re := hb
    _ ≤ Cfr / (s : ℝ) ^ 2 * (ntr (Yᴴ * Y)).re :=
        mul_le_mul_of_nonneg_right (hCfr s hs) hY0

end Kpz.LaxFamily
