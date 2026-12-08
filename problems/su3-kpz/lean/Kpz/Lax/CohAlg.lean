import Kpz.CurrentBound.Channel
import Kpz.Lax.Rect

/-!
# Coherent states: the pointwise algebra (lem:coherent)

* `Tc G` — the concrete channel `𝒯_G Y = τ_A(U_G^*(1 ⊗ Y)U_G)` on `Alg_I` (`chan_site`).
* `zs z = z^{⊗s}`, `cohv z ∈ Aux` its image (`‖cohv z‖² = |z|^{2s}`,
  `⟨cohv z, G_ab cohv z⟩ = s |z|^{2(s-1)} z̄_a z_b`).
* `gate_defect` — lem:coherent: for `g_z = 2zz^*/|z|² - 1`,
  `‖R_j(cohv z ⊗ ψ) - cohv z ⊗ (i g_z^{(j)} ψ)‖ ≤ (2/√(s+1)) |z|^s ‖ψ‖`, from the exact identity
  `D^*D = (4/(s+1)) |z|^{2(s-1)} (|z|² - (zz^*)^{(j)})`.
* `coh_tele` — the telescoped version for a product of gates (proof of lem:coherent-channel).
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker InnerProductSpace

namespace Kpz.Lax

open Kpz.CurrentBound

variable {d s r : ℕ} [NeZero d]

/-! ### Coherent vectors -/

section Coh

/-- `z^{⊗s}`. -/
def zs (z : Fin d → ℂ) : Cfg d s → ℂ := fun w => ∏ i, z (w i)

lemma zs_mem (z : Fin d → ℂ) : (WithLp.toLp 2 (zs (s := s) z)) ∈ symSub d s := by
  intro σ w
  show ∏ i, z ((w ∘ σ) i) = ∏ i, z (w i)
  exact Equiv.prod_comp σ (fun i => z (w i))

/-- The coherent vector `z^s ∈ Aux = Sym^s ℂ^d` (unnormalized). -/
def cohv (z : Fin d → ℂ) : SymIdx d s → ℂ := (symJ d s)ᴴ *ᵥ zs z

lemma symJ_cohv (z : Fin d → ℂ) : symJ d s *ᵥ cohv z = zs z := symJ_mulVec_conj (v := WithLp.toLp 2 (zs z)) (zs_mem z)

/-- `|z|²`. -/
def nr (z : Fin d → ℂ) : ℝ := ∑ a, ‖z a‖ ^ 2

lemma nr_nonneg (z : Fin d → ℂ) : 0 ≤ nr z := by unfold nr; positivity

lemma nr_ofReal (z : Fin d → ℂ) : ((nr z : ℝ) : ℂ) = ∑ a, star (z a) * z a := by
  unfold nr; push_cast
  apply Finset.sum_congr rfl; intro a _
  rw [Complex.star_def, Complex.conj_mul']

lemma eq_zero_of_nr (z : Fin d → ℂ) (h : nr z = 0) : z = 0 := by
  funext a
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => by positivity)).mp h a (mem_univ a)
  simpa using this

lemma star_zs_zs (z : Fin d → ℂ) : star (zs (s := s) z) ⬝ᵥ zs z = ((nr z : ℝ) : ℂ) ^ s := by
  rw [nr_ofReal, dotProduct]
  simp only [zs, Pi.star_apply, star_prod]
  simp_rw [← Finset.prod_mul_distrib]
  have := Finset.prod_univ_sum (fun _ : Fin s => (univ : Finset (Fin d)))
    (fun (_ : Fin s) (a : Fin d) => star (z a) * z a)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  simp

lemma star_cohv_cohv (z : Fin d → ℂ) :
    star (cohv (s := s) z) ⬝ᵥ cohv z = ((nr z : ℝ) : ℂ) ^ s := by
  unfold cohv
  rw [dot_mulVec_conj, conjTranspose_conjTranspose, symJ_mulVec_conj (v := WithLp.toLp 2 (zs z)) (zs_mem z), star_zs_zs]

/-- `⟨z^{⊗s}, e_yx^{(i)} z^{⊗s}⟩ = |z|^{2(s-1)} z̄_y z_x`. -/
lemma star_zs_loc (z : Fin d → ℂ) (i : Fin s) (y x : Fin d) :
    star (zs (s := s) z) ⬝ᵥ (loc i (eu y x) *ᵥ zs z)
      = ((nr z : ℝ) : ℂ) ^ (s - 1) * (star (z y) * z x) := by
  set f : Fin s → Fin d → ℂ := fun i' a =>
    if i' = i then (if a = y then star (z y) * z x else 0) else star (z a) * z a with hf
  have h1 : ∀ w : Cfg d s, star (zs z w) * (loc i (eu y x) *ᵥ zs z) w = ∏ i', f i' (w i') := by
    intro w
    rw [eu_loc_mulVec]
    by_cases hw : w i = y
    · rw [if_pos hw]
      simp only [zs, star_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro i' _
      by_cases hi : i' = i
      · subst hi; simp [hf, hw]
      · simp [hf, hi, Function.update_of_ne hi]
    · rw [if_neg hw, mul_zero]
      symm
      apply Finset.prod_eq_zero (mem_univ i)
      simp [hf, hw]
  rw [dotProduct]
  simp_rw [Pi.star_apply]
  have hpu := Finset.prod_univ_sum (fun _ : Fin s => (univ : Finset (Fin d))) f
  rw [Fintype.piFinset_univ] at hpu
  rw [Finset.sum_congr rfl (fun w _ => h1 w), ← hpu, ← Finset.mul_prod_erase _ _ (mem_univ i)]
  have h2 : ∑ a, f i a = star (z y) * z x := by simp [hf]
  have h3 : ∀ i' ∈ univ.erase i, ∑ a, f i' a = ((nr z : ℝ) : ℂ) := by
    intro i' hi'
    rw [nr_ofReal]; simp [hf, Finset.ne_of_mem_erase hi']
  rw [h2, Finset.prod_congr rfl h3, Finset.prod_const, Finset.card_erase_of_mem (mem_univ i),
    Finset.card_univ, Fintype.card_fin, mul_comm]

lemma star_cohv_symG (z : Fin d → ℂ) (y x : Fin d) :
    star (cohv (s := s) z) ⬝ᵥ (symG y x *ᵥ cohv z)
      = (s : ℂ) * ((nr z : ℝ) : ℂ) ^ (s - 1) * (star (z y) * z x) := by
  have e : symG (s := s) y x *ᵥ cohv z = (symJ d s)ᴴ *ᵥ (Gfull d s y x *ᵥ zs z) := by
    unfold symG cohv
    rw [← mulVec_mulVec, ← mulVec_mulVec, symJ_mulVec_conj (v := WithLp.toLp 2 (zs z)) (zs_mem z)]
  rw [e]
  unfold cohv
  rw [dot_mulVec_conj, conjTranspose_conjTranspose,
    symJ_mulVec_conj (v := WithLp.toLp 2 (Gfull d s y x *ᵥ zs z)) (Gfull_mem (v := WithLp.toLp 2 (zs z)) (zs_mem z) y x), Gfull, sum_mulVec']
  rw [dot_sum]
  simp_rw [star_zs_loc]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- `zz^*`. -/
def Pz (z : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ := vecMulVec z (star z)

/-- The reflection `g_z = 2zz^*/|z|² - 1` (`= -1` at `z = 0`). -/
def gz (z : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ := ((2 : ℂ) / ((nr z : ℝ) : ℂ)) • Pz z - 1

lemma Pz_conjTranspose (z : Fin d → ℂ) : (Pz z)ᴴ = Pz z := by
  ext a b; simp [Pz, vecMulVec_apply, mul_comm]

lemma Pz_mul_Pz (z : Fin d → ℂ) : Pz z * Pz z = ((nr z : ℝ) : ℂ) • Pz z := by
  ext a b
  simp only [Pz, Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, nr_ofReal, Pi.star_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro c _; ring

lemma Pz_zero_of_nr (z : Fin d → ℂ) (h : nr z = 0) : Pz z = 0 := by
  rw [eq_zero_of_nr z h]; ext a b; simp [Pz]

lemma gz_conjTranspose (z : Fin d → ℂ) : (gz z)ᴴ = gz z := by
  unfold gz
  rw [conjTranspose_sub, conjTranspose_smul, Pz_conjTranspose, conjTranspose_one]
  congr 2
  simp [Complex.ext_iff]

lemma gz_mul_Pz (z : Fin d → ℂ) (h : nr z ≠ 0) : gz z * Pz z = Pz z := by
  have h' : ((nr z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h
  unfold gz
  rw [Matrix.sub_mul, Matrix.smul_mul, Pz_mul_Pz, smul_smul, Matrix.one_mul,
    div_mul_cancel₀ _ h', two_smul]
  abel

lemma Pz_mul_gz (z : Fin d → ℂ) (h : nr z ≠ 0) : Pz z * gz z = Pz z := by
  have := congrArg conjTranspose (gz_mul_Pz z h)
  rwa [conjTranspose_mul, gz_conjTranspose, Pz_conjTranspose] at this

lemma gz_mul_gz (z : Fin d → ℂ) : gz z * gz z = 1 := by
  by_cases h : nr z = 0
  · unfold gz; rw [Pz_zero_of_nr z h]; simp
  · have hPg := Pz_mul_gz z h
    calc gz z * gz z = ((2 : ℂ) / ((nr z : ℝ) : ℂ)) • (Pz z * gz z) - gz z := by
          unfold gz
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = 1 := by
          rw [hPg]; unfold gz; abel

lemma gz_unitary (z : Fin d → ℂ) : (gz z)ᴴ * gz z = 1 := by
  rw [gz_conjTranspose, gz_mul_gz]

lemma gz_unitary' (z : Fin d → ℂ) : gz z * (gz z)ᴴ = 1 := by
  rw [gz_conjTranspose, gz_mul_gz]

end Coh

/-! ### lem:coherent -/

section Gate

/-- `R_j(z^s ⊗ ψ) - z^s ⊗ (i g_z^{(j)} ψ)`. -/
def Dz (j : Fin r) (z : Fin d → ℂ) : Matrix (Big d s r) (Cfg d r) ℂ :=
  (Fc d s r).R j * Kz (cohv z) - Kz (cohv z) * (Complex.I • loc j (gz z))

lemma Fc_R_eq (j : Fin r) :
    (Fc d s r).R j = (((Real.sqrt (W0 s))⁻¹ : ℝ) : ℂ) • (Complex.I •
      (Xop (Lc d s r) ((Fc d s r).U j) - (((s : ℂ) - 1) / 2) • 1)) := by
  rw [Fc_R, R0_eq]; rfl

lemma Kz_X_Kz (j : Fin r) (z : Fin d → ℂ) :
    (Kz (β := Cfg d r) (cohv (s := s) z))ᴴ * Xop (Lc d s r) ((Fc d s r).U j) * Kz (cohv z)
      = ((s : ℂ) * ((nr z : ℝ) : ℂ) ^ (s - 1)) • loc j (Pz z) := by
  unfold Xop MU.blk
  rw [Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [Matrix.mul_sum, Matrix.sum_mul, Fc_L_g, Fc_U_E, Kz_aux_site, star_cohv_symG]
  conv_rhs => rw [matrix_eq_sum_eu (Pz z), loc_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro x _
  rw [loc_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro y _
  rw [loc_smul, smul_smul]
  congr 1
  simp only [Pz, vecMulVec_apply, Pi.star_apply]
  ring

lemma sqrtW0 (s : ℕ) : Real.sqrt (W0 s) = ((s : ℝ) + 1) / 2 := by
  unfold W0
  rw [show ((s : ℝ) + 1) ^ 2 / 4 = (((s : ℝ) + 1) / 2) ^ 2 by ring]
  exact Real.sqrt_sq (by positivity)

/-- The exact identity behind lem:coherent. -/
lemma Dz_conj_mul (j : Fin r) (z : Fin d → ℂ) (hs : 1 ≤ s) (h : nr z ≠ 0) :
    (Dz (s := s) j z)ᴴ * Dz j z
      = ((4 / ((s : ℝ) + 1) * nr z ^ (s - 1) : ℝ) : ℂ) •
          (((nr z : ℝ) : ℂ) • (1 : Matrix (Cfg d r) (Cfg d r) ℂ) - loc j (Pz z)) := by
  set K := Kz (β := Cfg d r) (cohv (s := s) z)
  set R := (Fc d s r).R j with hR
  set c0 : ℂ := (((Real.sqrt (W0 s))⁻¹ : ℝ) : ℂ) with hc0def
  set n2 : ℂ := ((nr z : ℝ) : ℂ) with hn2def
  set B := loc j (gz z)
  set C' : Matrix (Fin d) (Fin d) ℂ := ((s : ℂ) * n2 ^ (s - 1)) • Pz z
    - (((s : ℂ) - 1) / 2 * n2 ^ s) • 1
  have hK : Kᴴ * K = n2 ^ s • 1 := by rw [Kz_conj_mul, star_cohv_cohv]
  have hRR : Rᴴ * R = 1 := ((Fc d s r).R_unitary j).1
  have hKRK : Kᴴ * R * K = (c0 * Complex.I) • loc j C' := by
    rw [hR, Fc_R_eq, ← hc0def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, Kz_X_Kz, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hK, smul_smul]
    simp only [C', loc_sub, loc_smul, loc_one, smul_smul]
    module
  have hC'h : C'ᴴ = C' := by
    simp only [C', conjTranspose_sub, conjTranspose_smul, Pz_conjTranspose, conjTranspose_one]
    congr 2
    · simp [n2, Complex.ext_iff, star_pow]
    · simp [n2, Complex.ext_iff, star_pow]
  have hc0 : star c0 = c0 := by simp [c0, Complex.ext_iff]
  have hKRK' : Kᴴ * (Rᴴ * K) = (-(c0 * Complex.I)) • loc j C' := by
    have := congrArg conjTranspose hKRK
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul,
      conjTranspose_loc, hC'h] at this
    rw [this]
    congr 1
    rw [star_mul', hc0, Complex.star_def, Complex.conj_I]; ring
  have hKRK2 : Kᴴ * (R * K) = (c0 * Complex.I) • loc j C' := by
    rw [← Matrix.mul_assoc, hKRK]
  have hBh : Bᴴ = B := by simp only [B, conjTranspose_loc, gz_conjTranspose]
  have hBB : B * B = 1 := by simp only [B, loc_mul_loc, gz_mul_gz, loc_one]
  have hgC : gz z * C' = n2 ^ (s - 1) • Pz z + (((s : ℂ) - 1) / 2 * n2 ^ s) • 1 := by
    simp only [C', Matrix.mul_sub, Matrix.mul_smul, gz_mul_Pz z h, Matrix.mul_one]
    unfold gz
    rw [smul_sub, smul_smul]
    have hn2 : n2 ≠ 0 := by rw [hn2def]; exact_mod_cast h
    have hpow : n2 ^ s = n2 * n2 ^ (s - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hpow]
    have : ((s : ℂ) - 1) / 2 * (n2 * n2 ^ (s - 1)) * (2 / n2) = ((s : ℂ) - 1) * n2 ^ (s - 1) := by
      field_simp <;> ring
    rw [this]
    module
  have hCg : C' * gz z = n2 ^ (s - 1) • Pz z + (((s : ℂ) - 1) / 2 * n2 ^ s) • 1 := by
    have := congrArg conjTranspose hgC
    rw [conjTranspose_mul, hC'h, gz_conjTranspose, conjTranspose_add, conjTranspose_smul,
      conjTranspose_smul, Pz_conjTranspose, conjTranspose_one] at this
    rw [this]
    congr 2
    · simp [n2, Complex.ext_iff, star_pow]
    · simp [n2, Complex.ext_iff, star_pow]
  -- expand D^*D
  have hD : (Dz (s := s) j z)ᴴ * Dz j z
      = n2 ^ s • (1 : Matrix (Cfg d r) (Cfg d r) ℂ) - c0 • (loc j C' * B + B * loc j C')
        + n2 ^ s • (B * B) := by
    unfold Dz
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_smul, hBh]
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    have e1 : Kᴴ * Rᴴ * (R * K) = n2 ^ s • 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Rᴴ, hRR, Matrix.one_mul, hK]
    have e2 : Kᴴ * Rᴴ * (K * (Complex.I • B)) = (-(c0 * Complex.I) * Complex.I) • (loc j C' * B) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Rᴴ, ← Matrix.mul_assoc Kᴴ, hKRK']
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      congr 1; ring
    have e3 : (star Complex.I • B) * Kᴴ * (R * K) = (star Complex.I * (c0 * Complex.I)) • (B * loc j C') := by
      rw [Matrix.mul_assoc, hKRK2]
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      congr 1; ring
    have e4 : (star Complex.I • B) * Kᴴ * (K * (Complex.I • B)) = n2 ^ s • (B * B) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Kᴴ, hK]
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.one_mul]
      congr 1
      rw [Complex.star_def, Complex.conj_I]
      linear_combination (-n2 ^ s) * Complex.I_sq
    rw [e1, e2, e3, e4]
    have hI : -(c0 * Complex.I) * Complex.I = c0 := by
      rw [neg_mul, mul_assoc, Complex.I_mul_I]; ring
    have hI' : star Complex.I * (c0 * Complex.I) = c0 := by
      rw [Complex.star_def, Complex.conj_I]; ring_nf; rw [Complex.I_sq]; ring
    rw [hI, hI']
    module
  rw [hD, hBB, loc_mul_loc, loc_mul_loc, hCg, hgC]
  simp only [loc_add, loc_smul, loc_one]
  have hc0v : c0 = 2 / ((s : ℂ) + 1) := by
    simp only [c0, sqrtW0]; push_cast; field_simp
  have hpow : n2 ^ s = n2 * n2 ^ (s - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hc0v, hpow]
  have hs1 : ((s : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
  push_cast
  rw [← hn2def]
  match_scalars <;> (field_simp; ring_nf) <;> simp

lemma dot_loc_Pz_nonneg (j : Fin r) (z : Fin d → ℂ) (ψ : Cfg d r → ℂ) :
    0 ≤ (star ψ ⬝ᵥ (loc j (Pz z) *ᵥ ψ)).re := by
  by_cases h : nr z = 0
  · rw [Pz_zero_of_nr z h, loc_zero]; simp
  · have hn : 0 < nr z := lt_of_le_of_ne (nr_nonneg z) (Ne.symm h)
    have e : loc j (Pz z) = (((nr z)⁻¹ : ℝ) : ℂ) • ((loc j (Pz z))ᴴ * loc j (Pz z)) := by
      rw [conjTranspose_loc, Pz_conjTranspose, loc_mul_loc, Pz_mul_Pz, loc_smul, smul_smul]
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ h, Complex.ofReal_one, one_smul]
    rw [e, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
      ← vn_mulVec_sq]
    positivity

/-- lem:coherent (operator form): `‖R_j(z^s ⊗ ψ) - z^s ⊗ (i g_z^{(j)} ψ)‖ ≤ (2/√(s+1)) |z|^s ‖ψ‖`. -/
theorem gate_defect (j : Fin r) (z : Fin d → ℂ) (hs : 1 ≤ s) (ψ : Cfg d r → ℂ) :
    vn (Dz (s := s) j z *ᵥ ψ) ≤ 2 / Real.sqrt ((s : ℝ) + 1) * Real.sqrt (nr z ^ s) * vn ψ := by
  by_cases h : nr z = 0
  · have hz := eq_zero_of_nr z h
    have hc : cohv (s := s) z = 0 := by
      unfold cohv
      have : zs (s := s) z = 0 := by
        funext w; simp only [zs, hz, Pi.zero_apply]
        exact Finset.prod_eq_zero (mem_univ ⟨0, by omega⟩) rfl
      rw [this, mulVec_zero]
    have hD : Dz (s := s) (r := r) j z = 0 := by
      unfold Dz; rw [hc]
      have : Kz (β := Cfg d r) (0 : SymIdx d s → ℂ) = 0 := by ext x c; simp [Kz]
      rw [this]; simp
    rw [hD, zero_mulVec]
    have : vn (0 : Big d s r → ℂ) = 0 := by unfold vn; simp
    rw [this]; have := vn_nonneg ψ; positivity
  · have hsq : vn (Dz (s := s) j z *ᵥ ψ) ^ 2
        ≤ (2 / Real.sqrt ((s : ℝ) + 1) * Real.sqrt (nr z ^ s) * vn ψ) ^ 2 := by
      rw [vn_mulVec_sq, Dz_conj_mul j z hs h, smul_mulVec, dotProduct_smul, smul_eq_mul,
        Complex.re_ofReal_mul, sub_mulVec, dotProduct_sub, Complex.sub_re, smul_mulVec,
        one_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, ← vn_sq_dot]
      have hP := dot_loc_Pz_nonneg j z ψ
      have hn := nr_nonneg z
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hpow : nr z ^ s = nr z * nr z ^ (s - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [hpow]
      have h4 : 0 ≤ 4 / ((s : ℝ) + 1) * nr z ^ (s - 1) := by positivity
      have h22 : (2 : ℝ) ^ 2 = 4 := by norm_num
      rw [h22]
      nlinarith [mul_nonneg h4 hP]
    have := vn_nonneg ψ
    exact (pow_le_pow_iff_left₀ (vn_nonneg _) (by positivity) two_ne_zero).mp hsq

/-! ### Telescoping over a product of gates -/

/-- `T_l = i^{|l|} Π_{j ∈ l} g^{(j)}`. -/
def Tl (z : Fin d → ℂ) (l : List (Fin r)) : Matrix (Cfg d r) (Cfg d r) ℂ :=
  (Complex.I ^ l.length) • (l.map fun j => loc j (gz z)).prod

lemma Tl_cons (z : Fin d → ℂ) (j : Fin r) (l : List (Fin r)) :
    Tl z (j :: l) = (Complex.I • loc j (gz z)) * Tl z l := by
  unfold Tl
  rw [List.length_cons, List.map_cons, List.prod_cons, pow_succ', Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]

lemma Tl_unitary (z : Fin d → ℂ) (l : List (Fin r)) : (Tl z l)ᴴ * Tl z l = 1 := by
  induction l with
  | nil => simp [Tl]
  | cons j l ih =>
    rw [Tl_cons, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Complex.I • _)ᴴ,
      conjTranspose_smul, conjTranspose_loc, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      loc_mul_loc, gz_unitary, loc_one]
    have : star Complex.I * Complex.I = 1 := by
      rw [Complex.star_def, Complex.conj_I]; ring_nf; rw [Complex.I_sq]; ring
    rw [this, one_smul, Matrix.one_mul, ih]

/-- Telescoping (proof of lem:coherent-channel): `‖U_l(z^s ⊗ ψ) - z^s ⊗ T_l ψ‖ ≤ |l| (2/√(s+1)) |z|^s ‖ψ‖`. -/
theorem coh_tele (z : Fin d → ℂ) (hs : 1 ≤ s) (l : List (Fin r)) (ψ : Cfg d r → ℂ) :
    vn (((Fc d s r).Ul l * Kz (β := Cfg d r) (cohv (s := s) z) - Kz (cohv z) * Tl z l) *ᵥ ψ)
      ≤ l.length * (2 / Real.sqrt ((s : ℝ) + 1) * Real.sqrt (nr z ^ s)) * vn ψ := by
  induction l generalizing ψ with
  | nil =>
    simp only [Frame.Ul, List.map_nil, List.prod_nil, Matrix.one_mul, Tl, List.length_nil,
      pow_zero, one_smul, Matrix.mul_one, sub_self, zero_mulVec, CharP.cast_eq_zero, zero_mul]
    unfold vn; simp
  | cons j l ih =>
    have e : (Fc d s r).Ul (j :: l) * Kz (β := Cfg d r) (cohv (s := s) z)
          - Kz (cohv z) * Tl z (j :: l)
        = (Fc d s r).R j * ((Fc d s r).Ul l * Kz (β := Cfg d r) (cohv (s := s) z)
          - Kz (cohv z) * Tl z l) + Dz (s := s) j z * Tl z l := by
      rw [Frame.Ul_cons, Tl_cons]; unfold Dz
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    rw [e, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    refine (vn_add_le _ _).trans ?_
    rw [vn_mulVec_isometry ((Fc d s r).R_unitary j).1]
    have h2 := gate_defect (r := r) j z hs (Tl z l *ᵥ ψ)
    rw [vn_mulVec_isometry (Tl_unitary z l)] at h2
    have h1 := ih ψ
    rw [List.length_cons]; push_cast
    linarith

end Gate

end Kpz.Lax
