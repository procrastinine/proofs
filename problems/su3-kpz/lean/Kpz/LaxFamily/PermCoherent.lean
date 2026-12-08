import Kpz.LaxFamily.PermReal
import Kpz.LaxFamily.PermFresh
import Kpz.Lax.CohAlg

/-!
# The permutation chain: (R4)

(R4) for the permutation chain (the permutation-chain example after def:lax-family: (R4) is lem:coherent). With `z = e_0`, the coherent
vector `ξ_s = z^{⊗s} ∈ Sym^s ℂ^d` and the reflection `g_z = 2|z⟩⟨z| - 1 = diag(1, -1, …, -1)`,
lem:coherent (`Kpz.Lax.gate_defect`, on one site) gives
`‖R_s(0)(ξ_s ⊗ ψ) - ξ_s ⊗ i g_z ψ‖ ≤ 2(s+1)^{-1/2} ‖ψ‖`.
The reflection is `g_z = ω' exp(iπ_V(θ))` for `π_V(θ) = π(E_00 - 1/d)` and a phase `ω'`, so
(R4) holds with `C_coh = 2` and `ω_s = i/ω'`. The adjoint condition is
`Σ_b τ(D^b g D^b g^*) = ((d-2)² - 1)/(2d)`, of modulus `< (d² - 1)/(2d) = N c_V`.

* `perm_R4`: (R4) for the permutation chain.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset Kpz.Lax
open scoped Kronecker

namespace Kpz.LaxFamily

open Kpz.CurrentBound

/-! ### One site of Part I's frame -/

section OneSite

variable {d : ℕ} [NeZero d] (s : ℕ)

/-- `(ℂ^d)^{⊗1} = ℂ^d`. -/
def e1 : Cfg d 1 ≃ Fin d := Equiv.funUnique (Fin 1) (Fin d)

/-- `Sym^s ⊗ (ℂ^d)^{⊗1} = Sym^s ⊗ ℂ^d`. -/
def E1 : Big d s 1 ≃ SymIdx d s × Fin d := Equiv.prodCongr (Equiv.refl _) e1

lemma e1_apply (w : Cfg d 1) : e1 w = w 0 := rfl

lemma e1_symm_apply (x : Fin d) (i : Fin 1) : (e1 (d := d)).symm x i = x := rfl

lemma cfg1_update (w w' : Cfg d 1) : w' = Function.update w 0 (w' 0) := by
  funext i; fin_cases i; simp

/-- Reindexing `Big d s 1` as `Sym^s ⊗ ℂ^d`. -/
def ri : Matrix (Big d s 1) (Big d s 1) ℂ ≃ₐ[ℂ] Matrix (SymIdx d s × Fin d) (SymIdx d s × Fin d) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (E1 s)

lemma ri_apply (M : Matrix (Big d s 1) (Big d s 1) ℂ) (i j : SymIdx d s × Fin d) :
    ri s M i j = M ((E1 s).symm i) ((E1 s).symm j) := rfl

lemma ri_aux (M : Matrix (SymIdx d s) (SymIdx d s) ℂ) :
    ri s (auxHom (SymIdx d s) (Cfg d 1) M) = auxHom (SymIdx d s) (Fin d) M := by
  ext ⟨a, x⟩ ⟨a', x'⟩
  rw [ri_apply]
  simp only [auxHom_apply, kronecker_apply, Matrix.one_apply, E1, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map, Equiv.refl_symm, Equiv.refl_apply]
  congr 1
  by_cases h : x = x'
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro h'; exact h (by simpa using congrArg (e1 (d := d)) h')

lemma ri_site (o : Matrix (Fin d) (Fin d) ℂ) :
    ri s (siteHom (SymIdx d s) (Cfg d 1) (loc 0 o)) = siteHom (SymIdx d s) (Fin d) o := by
  ext ⟨a, x⟩ ⟨a', x'⟩
  rw [ri_apply]
  simp only [siteHom_apply, kronecker_apply, E1, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Prod.map, Equiv.refl_symm, Equiv.refl_apply]
  congr 1
  rw [loc_apply, if_pos (cfg1_update _ _)]
  rfl

lemma ri_R : ri s ((Fc d s 1).R 0)
    = (((Real.sqrt (W0 s))⁻¹ : ℝ) : ℂ) • (Complex.I • Zop (symL d s) (symU d s)) := by
  rw [Fc_R_eq, map_smul, map_smul]
  congr 2
  rw [Zop, map_sub, map_smul, map_one]
  congr 1
  unfold Xop MU.blk
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  show ri s ((Lc d s 1).g y x * ((Fc d s 1).U 0).E x y) = (symL d s).g y x * (symU d s).E x y
  rw [map_mul, Fc_L_g, Fc_U_E, ri_aux, ri_site]
  rfl

/-- Matrix-vector products commute with reindexing. -/
lemma mulVec_comp_equiv {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (E : m ≃ n) (M : Matrix m m ℂ) (w : n → ℂ) :
    M *ᵥ (w ∘ E) = (reindex E E M *ᵥ w) ∘ E := by
  funext x
  simp only [mulVec, dotProduct, Function.comp, reindex_apply, submatrix_apply,
    Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp E (fun y => M x (E.symm y) * w y)]
  simp only [Equiv.symm_apply_apply]

lemma nsq_comp_equiv {m n : Type*} [Fintype m] [Fintype n] (E : m ≃ n) (w : n → ℂ) :
    nsq (w ∘ E) = nsq w := by
  unfold nsq
  exact Equiv.sum_comp E (fun i => ‖w i‖ ^ 2)

lemma nsq_eq_vn_sq {m : Type*} [Fintype m] [DecidableEq m] (w : m → ℂ) : nsq w = vn w ^ 2 := by
  rw [vn_sq]; rfl

lemma loc_mulVec (o : Matrix (Fin d) (Fin d) ℂ) (ψ : Fin d → ℂ) :
    loc 0 o *ᵥ (ψ ∘ e1) = (o *ᵥ ψ) ∘ e1 := by
  funext w
  simp only [mulVec, dotProduct, Function.comp, loc_apply, if_pos (cfg1_update _ _), e1_apply]
  exact Equiv.sum_comp (e1 (d := d)) (fun x => o (w 0) x * ψ x)

lemma Kz_mulVec_comp (ξ : SymIdx d s → ℂ) (ψ : Fin d → ℂ) :
    Kz (β := Cfg d 1) ξ *ᵥ (ψ ∘ e1) = kvec ξ ψ ∘ E1 s := by
  funext x
  rw [Kz_mulVec]; rfl

/-- lem:coherent on one site: `‖R_s(0)(ξ ⊗ ψ) - ξ ⊗ i g_z ψ‖² ≤ 4|z|^{2s}/(s+1) ‖ψ‖²` with
`ξ = z^{⊗s}`. -/
lemma coherent_one (z : Fin d → ℂ) (hs : 1 ≤ s) (ψ : Fin d → ℂ) :
    nsq (((((Real.sqrt (W0 s))⁻¹ : ℝ) : ℂ) • (Complex.I • Zop (symL d s) (symU d s)))
        *ᵥ kvec (cohv (s := s) z) ψ - kvec (cohv (s := s) z) ((Complex.I • gz z) *ᵥ ψ))
      ≤ (2 / Real.sqrt ((s : ℝ) + 1) * Real.sqrt (nr z ^ s)) ^ 2 * nsq ψ := by
  have h := gate_defect (r := 1) 0 z hs (ψ ∘ e1)
  have hD : Dz (s := s) (0 : Fin 1) z *ᵥ (ψ ∘ e1)
      = (((((Real.sqrt (W0 s))⁻¹ : ℝ) : ℂ) • (Complex.I • Zop (symL d s) (symU d s)))
        *ᵥ kvec (cohv (s := s) z) ψ - kvec (cohv (s := s) z) ((Complex.I • gz z) *ᵥ ψ)) ∘ E1 s := by
    have h2 : (Complex.I • loc 0 (gz z)) *ᵥ (ψ ∘ e1) = ((Complex.I • gz z) *ᵥ ψ) ∘ e1 := by
      rw [Matrix.smul_mulVec, loc_mulVec, Matrix.smul_mulVec]; rfl
    unfold Dz
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Kz_mulVec_comp, h2,
      Kz_mulVec_comp, mulVec_comp_equiv (E1 s)]
    show (ri s ((Fc d s 1).R 0) *ᵥ _) ∘ _ - _ = _
    rw [ri_R]; rfl
  rw [hD] at h
  rw [nsq_eq_vn_sq, nsq_eq_vn_sq]
  have h0 : 0 ≤ vn ((((((Real.sqrt (W0 s))⁻¹ : ℝ) : ℂ) • (Complex.I • Zop (symL d s) (symU d s)))
        *ᵥ kvec (cohv (s := s) z) ψ - kvec (cohv (s := s) z) ((Complex.I • gz z) *ᵥ ψ))) :=
    vn_nonneg _
  have hc : ∀ w : SymIdx d s × Fin d → ℂ, vn (w ∘ E1 s) = vn w := by
    intro w
    have h1 := nsq_comp_equiv (E1 s) w
    rw [nsq_eq_vn_sq, nsq_eq_vn_sq] at h1
    exact (sq_eq_sq₀ (vn_nonneg _) (vn_nonneg _)).mp h1
  have hc' : vn (ψ ∘ e1) = vn ψ := by
    have h1 := nsq_comp_equiv (e1 (d := d)) ψ
    rw [nsq_eq_vn_sq, nsq_eq_vn_sq] at h1
    exact (sq_eq_sq₀ (vn_nonneg _) (vn_nonneg _)).mp h1
  rw [hc, hc'] at h
  rw [← mul_pow]
  exact pow_le_pow_left₀ h0 h 2

end OneSite

/-! ### The data of (R4) -/

section Data

variable {N d : ℕ} {S : Setting N d}

/-- `z = e_0`. -/
def ez (d : ℕ) [NeZero d] : Fin d → ℂ := Pi.single 0 1

lemma nr_ez (d : ℕ) [NeZero d] : nr (ez d) = 1 := by
  unfold nr ez
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma gz_ez (d : ℕ) [NeZero d] :
    gz (ez d) = Matrix.diagonal (fun x => if x = 0 then (1 : ℂ) else -1) := by
  unfold gz Pz
  rw [nr_ez]
  ext x y
  simp only [ez, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
    Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hxy : x = y <;>
    simp_all [Pi.single_apply] <;> norm_num

/-- The phase `ω' = -e^{-iπ/d}` with `exp(iπ(E_00 - 1/d)) = ω' g_z`. -/
def phz (d : ℕ) : ℂ := -Complex.exp (-(((Real.pi / d : ℝ)) : ℂ) * Complex.I)

lemma norm_phz (d : ℕ) : ‖phz d‖ = 1 := by
  unfold phz
  rw [norm_neg, show -(((Real.pi / d : ℝ)) : ℂ) * Complex.I = ((-(Real.pi / d) : ℝ) : ℂ) * Complex.I
    by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

lemma phz_ne (d : ℕ) : phz d ≠ 0 := by
  intro h; have := norm_phz d; rw [h, norm_zero] at this; exact zero_ne_one this

lemma act_θ (hS : IsDefiningSU S) [NeZero d] :
    Complex.I • S.V.act (Real.pi • torusH S 0)
      = Matrix.diagonal (fun x => Complex.I * ((Real.pi : ℂ) * ((if x = 0 then 1 else 0) - 1 / d))) := by
  rw [Rep.act_smul, act_torusH hS]
  ext x y
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, Matrix.one_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    rcases eq_or_ne x 0 with hx | hx
    · subst hx; simp
    · simp [hx, hx.symm]
  · simp [hxy]
    intro h1 h2; exact absurd (h1.symm.trans h2) hxy

lemma exp_θ (hS : IsDefiningSU S) [NeZero d] :
    NormedSpace.exp (Complex.I • S.V.act (Real.pi • torusH S 0)) = phz d • gz (ez d) := by
  rw [act_θ hS, Matrix.exp_diagonal, gz_ez, Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  ext x y
  simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, phz]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl, if_pos rfl]
    by_cases hx : x = 0
    · rw [if_pos hx, if_pos hx, mul_one]
      rw [show Complex.I * ((Real.pi : ℂ) * (1 - 1 / d))
          = (Real.pi : ℂ) * Complex.I + (-(((Real.pi / d : ℝ)) : ℂ) * Complex.I) by
        push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    · rw [if_neg hx, if_neg hx]
      rw [show Complex.I * ((Real.pi : ℂ) * (0 - 1 / d)) = -(((Real.pi / d : ℝ)) : ℂ) * Complex.I by
        push_cast; ring]
      ring
  · rw [if_neg hxy, if_neg hxy, mul_zero]

end Data

/-! ### (R4) -/

variable {N d : ℕ} {S : Setting N d}

lemma IsDefiningSU.card (hS : IsDefiningSU S) : (N : ℝ) = (d : ℝ) ^ 2 - 1 := by
  have hd : (d : ℂ) ≠ 0 := by have := S.two_le; exact_mod_cast (show d ≠ 0 by omega)
  have h1 := congrArg trace (hS.sum_mul_mul 1)
  simp only [Matrix.mul_one, trace_sum, trace_smul, trace_sub, trace_one, Fintype.card_fin,
    smul_eq_mul] at h1
  rw [Finset.sum_congr rfl fun b _ => (show trace (S.V.T b * S.V.T b) = 1 / 2 by
    rw [hS.2.1 b b, if_pos rfl])] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h2 : ((N : ℝ) : ℂ) = (((d : ℝ) ^ 2 - 1 : ℝ) : ℂ) := by
    push_cast
    field_simp at h1
    linear_combination h1
  exact_mod_cast h2

/-- The adjoint condition of (R4) for `g = ω' g_z`. -/
lemma perm_cadj (hS : IsDefiningSU S) [NeZero d] (hN : 0 < N) :
    ‖∑ b, ntr (S.V.T b * (phz d • gz (ez d)) * S.V.T b * (phz d • gz (ez d))ᴴ)‖ < N * S.V.cT := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast S.two_le
  have hd : (d : ℂ) ≠ 0 := by have := S.two_le; exact_mod_cast (show d ≠ 0 by omega)
  set G := gz (ez d) with hG
  have hph : phz d * star (phz d) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_phz]; simp
  have hsum : ∑ b, ntr (S.V.T b * (phz d • G) * S.V.T b * (phz d • G)ᴴ)
      = (1 / d : ℂ) * ((1 / 2 : ℂ) * (trace G * trace G - (1 / d : ℂ) * trace (G * G))) := by
    have e : ∀ b, S.V.T b * (phz d • G) * S.V.T b * (phz d • G)ᴴ = S.V.T b * G * S.V.T b * G := by
      intro b
      rw [conjTranspose_smul, hG, gz_conjTranspose, ← hG]
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm (star (phz d)) (phz d),
        hph, one_smul]
    simp only [e, ntr, Fintype.card_fin, ← Finset.mul_sum, ← trace_sum, ← Finset.sum_mul,
      hS.sum_mul_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, trace_smul, trace_sub,
      smul_eq_mul]
    ring
  have hGG : G * G = 1 := gz_mul_gz _
  have htrG : trace G = 2 - d := by
    rw [hG, gz_ez, trace_diagonal]
    have e : ∀ x : Fin d, (if x = 0 then (1 : ℂ) else -1) = 2 * (if x = 0 then 1 else 0) - 1 := by
      intro x; split_ifs <;> norm_num
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hsum, hGG, htrG, trace_one, Fintype.card_fin, permData_cV hS hN, hS.card]
  have hval : (1 / d : ℂ) * ((1 / 2 : ℂ) * ((2 - d) * (2 - d) - (1 / d : ℂ) * d))
      = ((((d : ℝ) - 1) * ((d : ℝ) - 3) / (2 * d) : ℝ) : ℂ) := by
    push_cast; field_simp; ring
  rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  have hd0 : (0 : ℝ) < 2 * d := by linarith
  constructor
  · rw [lt_div_iff₀ hd0]
    field_simp
    nlinarith
  · rw [div_lt_iff₀ hd0]
    field_simp
    nlinarith

/-- (R4) for the permutation chain, with `C_coh = 2`. -/
theorem perm_R4 (hS : IsDefiningSU S) (hN : 0 < N) : (permData S hS).R4 := by
  have : NeZero d := ⟨by have := S.two_le; omega⟩
  refine ⟨Real.pi • torusH S 0, 2, fun s => cohv (s := s) (ez d),
    fun _ => Complex.I * (phz d)⁻¹, fun s hs => ⟨?_, ?_, fun ψ => ?_⟩, ?_⟩
  · have h := star_cohv_cohv (s := s) (ez d)
    rw [nr_ez] at h
    rw [nsq_eq_vn_sq, vn_sq_dot, h]
    simp
  · rw [norm_mul, Complex.norm_I, norm_inv, norm_phz]; simp
  · rw [exp_θ hS]
    have hR : (permData S hS).R s 0
        = (((Real.sqrt (W0 s))⁻¹ : ℝ) : ℂ) • (Complex.I • Zop (symL d s) (symU d s)) := by
      rw [permData_R, Rof, ← symZ hS s]
      simp only [Complex.ofReal_zero, zero_smul, zero_add, W0, Complex.ofReal_inv]
      congr 3
      ring_nf
    have hk : (Complex.I * (phz d)⁻¹) • kvec (cohv (s := s) (ez d)) ((phz d • gz (ez d)) *ᵥ ψ)
        = kvec (cohv (s := s) (ez d)) ((Complex.I • gz (ez d)) *ᵥ ψ) := by
      funext x
      simp only [kvec, Pi.smul_apply, Matrix.smul_mulVec, smul_eq_mul]
      field_simp [phz_ne d]
    rw [hR, hk]
    have h := coherent_one s (ez d) hs ψ
    rw [nr_ez, one_pow, Real.sqrt_one, mul_one, div_pow, Real.sq_sqrt (by positivity)] at h
    refine h.trans ?_
    have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have hψ : 0 ≤ nsq ψ := Finset.sum_nonneg fun i _ => by positivity
    apply mul_le_mul_of_nonneg_right _ hψ
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [exp_θ hS]
    exact perm_cadj hS hN

end Kpz.LaxFamily
