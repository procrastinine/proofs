import Kpz.LaxFamily.PermLax
import Kpz.Lax.HS

/-!
# The permutation chain: (R7)

(R7) for the permutation chain with `C_fr = 16`, i.e. `p_s ≤ 16/s²` (the permutation-chain example after def:lax-family: (R7) is
lem:fresh with `p_s = γ_s/W_0²`). Every traceless `Y ∈ M_d(ℂ)` is `π_V` of an element of
`𝔤_ℂ`, so lem:lf-onesite(ii) (`lfOnesite`) gives `τ_site(R_s(0)^*(1 ⊗ Y)R_s(0)) = Q(Y)/W_s`
(`κ = 1`), whose squared norm is `γ_s τ(Y^*Y)/W_s²` by lem:onesite(iv) (`ntr_QQ`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset Kpz.Lax
open scoped Kronecker

namespace Kpz.LaxFamily

open QLin

variable {N d : ℕ} {S : Setting N d}

lemma permData_R (hS : IsDefiningSU S) (s : ℕ) (u : ℝ) :
    (permData S hS).R s u
      = Rof (symAux S hS s) 2 ((s : ℝ) / d - ((s : ℝ) - 1) / 2) (((s : ℝ) + 1) ^ 2 / 4) u := rfl

/-- `τ_site(R_s(0)^*(1 ⊗ Y)R_s(0)) = Q(Y)/W_s` for traceless `Y`. -/
lemma perm_fresh_map (hS : IsDefiningSU S) (hN : 0 < N) (s : ℕ)
    (Y : Matrix (Fin d) (Fin d) ℂ) (hY : trace Y = 0) :
    trR (((permData S hS).R s 0)ᴴ * (1 ⊗ₖ Y) * (permData S hS).R s 0)
      = (((((s : ℝ) + 1) ^ 2 / 4)⁻¹ : ℝ) : ℂ) • (symRep d s).Q Y := by
  have hd : (d : ℝ) ≠ 0 := by have := S.two_le; exact_mod_cast (show d ≠ 0 by omega)
  have hW : (0 : ℝ) < ((s : ℝ) + 1) ^ 2 / 4 := by positivity
  have hZ : Zof (symAux S hS s) 2 ((s : ℝ) / d - ((s : ℝ) - 1) / 2)
      * Zof (symAux S hS s) 2 ((s : ℝ) / d - ((s : ℝ) - 1) / 2)
      = ((((s : ℝ) + 1) ^ 2 / 4 : ℝ) : ℂ) • 1 := by
    rw [symZ, Z_mul_Z (symCommU d s)]; rfl
  have h2 := (lfOnesite N d S (SymIdx d s) (symAux S hS s) 2 _ _ hW hZ).2.2.1
  set θ : Fin N → ℂ := fun b => 2 * trace (S.V.T b * Y) with hθ
  have hYθ : Y = S.V.act (fun b => (θ b).re) + Complex.I • S.V.act (fun b => (θ b).im) := by
    conv_lhs => rw [hS.complete Y hY]
    unfold Rep.act
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _
    rw [smul_smul, ← add_smul]
    congr 1
    rw [mul_comm Complex.I]
    exact (Complex.re_add_im _).symm
  have hQθ : (symRep d s).Q Y = (symAux S hS s).act (fun b => (θ b).re)
      + Complex.I • (symAux S hS s).act (fun b => (θ b).im) := by
    rw [hYθ, Q_add, Q_smul]
    unfold Rep.act
    rw [Q_sum, Q_sum]
    simp_rw [Q_smul]
    rfl
  have hcoef : (2 : ℝ) ^ 2 * S.V.cT * S.𝔤.Cadj / 2 / ((0 : ℝ) ^ 2 + ((s : ℝ) + 1) ^ 2 / 4)
      = (((s : ℝ) + 1) ^ 2 / 4)⁻¹ := by
    rw [permData_cV hS hN, hS.Cadj hN]
    field_simp
    ring
  conv_lhs => rw [hYθ]
  rw [kronecker_add, kronecker_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    trR_add, trR_smul, permData_R, (h2 _ 0).1, (h2 _ 0).1, hcoef, hQθ, smul_add,
    smul_comm Complex.I]

/-- (R7) for the permutation chain, with `C_fr = 16`. -/
theorem perm_R7 (hS : IsDefiningSU S) (hN : 0 < N) : (permData S hS).R7 := by
  refine ⟨16, fun s hs Y hY => ?_⟩
  have hd : (d : ℝ) ≠ 0 := by have := S.two_le; exact_mod_cast (show d ≠ 0 by omega)
  have hd0 : (0 : ℝ) < d := by have := S.two_le; exact_mod_cast (show 0 < d by omega)
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  rw [perm_fresh_map hS hN s Y hY]
  set c : ℝ := (((s : ℝ) + 1) ^ 2 / 4)⁻¹ with hc
  have hQ : ((c : ℂ) • (symRep d s).Q Y)ᴴ * ((c : ℂ) • (symRep d s).Q Y)
      = ((c ^ 2 : ℝ) : ℂ) • ((symRep d s).Q Yᴴ * (symRep d s).Q Y) := by
    rw [conjTranspose_smul, Q_conjTranspose _ symRep_star, smul_mul_assoc, mul_smul_comm,
      smul_smul]
    congr 1
    simp [Complex.conj_ofReal, sq]
  rw [hQ, ntr_smul, ntr_QQ S.two_le s _ _ hY]
  -- `Tr(Y^*Y) = d τ(Y^*Y)` with `τ(Y^*Y) = t ≥ 0` real
  set t : ℝ := (ntr (Yᴴ * Y)).re with ht
  have ht0 : 0 ≤ t := re_ntr_conjTranspose_mul_self_nonneg Y
  have htr : trace (Yᴴ * Y) = ((d * t : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re, ht, re_ntr_eq, Fintype.card_fin]
      field_simp
    · rw [Complex.ofReal_im]; exact trace_self_im Y
  rw [htr]
  have hK : K2 d s = (((s : ℝ) * (s + d) / (d * (d + 1)) : ℝ) : ℂ) := by
    unfold K2; push_cast; rfl
  rw [hK, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  -- `c² γ_s ≤ 16/s²`
  have hγ : (s : ℝ) * (s + d) / (d * (d + 1)) * (d * t) = (s : ℝ) * (s + d) / (d + 1) * t := by
    field_simp
  rw [hγ]
  have hγs : (s : ℝ) * (s + d) / (d + 1) ≤ (s : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (show (s : ℝ) ≤ (s : ℝ) ^ 2 by nlinarith) hd0.le]
  have hc2 : c ^ 2 * (s : ℝ) ^ 2 ≤ 16 / (s : ℝ) ^ 2 := by
    rw [hc, inv_pow, ← div_eq_inv_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : ((s : ℝ) + 1) ^ 4 ≥ (s : ℝ) ^ 4 := by
      apply pow_le_pow_left₀ (by positivity); linarith
    nlinarith
  calc c ^ 2 * ((s : ℝ) * (s + d) / (d + 1) * t)
      = (c ^ 2 * ((s : ℝ) * (s + d) / (d + 1))) * t := by ring
    _ ≤ (c ^ 2 * (s : ℝ) ^ 2) * t := by
        apply mul_le_mul_of_nonneg_right _ ht0
        exact mul_le_mul_of_nonneg_left hγs (by positivity)
    _ ≤ 16 / (s : ℝ) ^ 2 * t := mul_le_mul_of_nonneg_right hc2 ht0

end Kpz.LaxFamily
