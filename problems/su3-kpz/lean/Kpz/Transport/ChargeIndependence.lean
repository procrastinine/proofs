import Kpz.Fibre.Chain
import Kpz.Fibre.WardSym
import Kpz.Inputs.Fourier
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Independence of normalized transport correlations from the selected colour charge. -/
noncomputable section
open Matrix Finset Complex MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace
namespace Kpz.Transport

open Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Lax
variable {d : ℕ} [NeZero d]

private def entry (t : ℝ) (x : ℤ) (i j : Fin d) : ℂ :=
  ⟪qv (eu i i) x, U t (qv (eu j j) 0)⟫_ℂ

private theorem entry_perm (t : ℝ) (x : ℤ) (σ : Equiv.Perm (Fin d)) (i j : Fin d) :
    entry t x (σ i) (σ j) = entry t x i j := by
  let G := (σ⁻¹).permMatrix ℂ
  have hG : G * Gᴴ = 1 := by
    simp [G, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
  have he (a : Fin d) : G * eu a a * Gᴴ = eu (σ a) (σ a) := by
    rw [show Gᴴ = σ.permMatrix ℂ by simp [G, Matrix.conjTranspose_permMatrix]]
    change σ.symm.toPEquiv.toMatrix * eu a a * σ.toPEquiv.toMatrix = _
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    ext m n
    simp [eu_apply, ← Equiv.apply_eq_iff_eq_symm_apply]
  unfold entry
  rw [← he, ← he, ← Gam_qv hG, ← Gam_qv hG, ← Gam_U hG, inner_Gam]

private theorem pair_perm {i j a b : Fin d} (hij : i ≠ j) (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin d), σ i = a ∧ σ j = b := by
  let τ := Equiv.swap i a
  have hi : τ i = a := Equiv.swap_apply_left _ _
  have hn : τ j ≠ a := hi ▸ (τ.injective.ne hij.symm)
  refine ⟨τ.trans (Equiv.swap (τ j) b), ?_, ?_⟩
  · simp only [Equiv.trans_apply, hi, Equiv.swap_apply_of_ne_of_ne hn.symm hab]
  · exact Equiv.swap_apply_left _ _

private theorem entry_shape (hd : 2 ≤ d) (t : ℝ) (x : ℤ) :
    ∃ D O : ℂ, ∀ i j : Fin d, entry t x i j = O + if i = j then D - O else 0 := by
  let a : Fin d := ⟨0, by omega⟩
  let b : Fin d := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a,b]
  refine ⟨entry t x a a, entry t x a b, ?_⟩
  intro i j
  by_cases e : i = j
  · subst j
    simpa using entry_perm t x (Equiv.swap a i) a a
  · obtain ⟨σ, hi, hj⟩ := pair_perm hab e
    simpa [e,hi,hj] using entry_perm t x σ a b

private theorem qv_diag (w : Fin d → ℝ) (x : ℤ) :
    qv (diagonal (fun i => (w i : ℂ))) x = ∑ i, (w i : ℂ) • qv (eu i i) x := by
  have h : diagonal (fun i => (w i : ℂ)) = ∑ i, (w i : ℂ) • eu i i := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, eu_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases e : a = b
    · subst b; simp [eq_comm]
    · have hn (i : Fin d) : ¬ (i = a ∧ i = b) := fun h => e (h.1.symm.trans h.2)
      simp [e, hn]
  unfold qv
  rw [h, loc_sum, emb_sum]
  simp_rw [loc_smul, emb_smul]

private theorem diag_correlation (t : ℝ) (x : ℤ) (D O : ℂ)
    (hDO : ∀ i j : Fin d, entry t x i j = O + if i = j then D - O else 0)
    (w : Fin d → ℝ) (hz : ∑ i, w i = 0) :
    ⟪qv (diagonal (fun i => (w i : ℂ))) x, U t (qv (diagonal (fun i => (w i : ℂ))) 0)⟫_ℂ =
      ((∑ i, w i ^ 2 : ℝ) : ℂ) * (D - O) := by
  have hz' : ∑ i, (w i : ℂ) = 0 := by exact_mod_cast hz
  rw [qv_diag, qv_diag, map_sum, sum_inner]
  simp_rw [map_smul, inner_smul_left, inner_sum, inner_smul_right, Complex.conj_ofReal]
  change ∑ i, (w i : ℂ) * (∑ j, (w j : ℂ) * entry t x i j) = _
  simp_rw [hDO, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hz', zero_mul, zero_add,
    mul_ite, mul_zero]
  simp [← mul_assoc, ← Finset.sum_mul, sq, eq_comm]

private theorem charge_formula (t : ℝ) (x : ℤ) (D O : ℂ)
    (hDO : ∀ i j : Fin d, entry t x i j = O + if i = j then D - O else 0)
    {q : Matrix (Fin d) (Fin d) ℂ} (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) :
    ct q t x = d * (D - O).re := by
  obtain ⟨G,hG,w,hw,hD⟩ := exists_unitary_real_diag hqH hq
  let Q := diagonal (fun i => (w i : ℂ))
  have hχ : chi Q = (∑ i, w i ^ 2) / d := by
    simp [Q, chi, diagonal_mul_diagonal, sq]
  have hn := (chi_pos hqH hq0).ne'
  rw [← chi_conj hG, hD, hχ] at hn
  rw [← ct_conj hG, hD, ct, Kpz.Setting.Bond.ct, diag_correlation t x D O hDO w hw, hχ]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  field_simp [div_ne_zero_iff.mp hn |>.1]

end Kpz.Transport

namespace Kpz.Main

open Kpz.Fibre Kpz.Setting
open Kpz.Transport
variable {d : ℕ} [NeZero d]

/-- Every admissible colour charge gives exactly the same normalized correlation at each site and time. -/
theorem charge_independence (hd : 2 ≤ d) {q q' : Matrix (Fin d) (Fin d) ℂ}
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (hH' : q'ᴴ = q') (h0' : q' ≠ 0) (ht' : trace q' = 0) (t : ℝ) (x : ℤ) :
    ct q t x = ct q' t x := by
  obtain ⟨D,O,h⟩ := entry_shape hd t x
  exact (charge_formula t x D O h hH h0 ht).trans (charge_formula t x D O h hH' h0' ht').symm

/-- Both spectral measures are independent of the colour charge, including at zero momentum. -/
theorem spectral_charge_independence (hd : 2 ≤ d) {q q' : Matrix (Fin d) (Fin d) ℂ}
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (hH' : q'ᴴ = q') (h0' : q' ≠ 0) (ht' : trace q' = 0) (k : ℝ) :
    Sk q k = Sk q' k ∧ Ik q k = Ik q' k := by
  have hS (l : ℝ) : Sk q l = Sk q' l := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_Sk_eq hH h0 ht, charFun_Sk_eq hH' h0' ht']
    simp_rw [charge_independence hd hH h0 ht hH' h0' ht' t]
  refine ⟨hS k, Measure.ext_of_charFun ?_⟩
  have he : ∀ᵐ l : ℝ, Ik q l = Ik q' l := by
    filter_upwards [Kpz.Fibre.ae_Dk_ne_zero] with l hl
    have h := Sk_ward hH h0 ht l
    rw [hS, Sk_ward hH' h0' ht'] at h
    ext A hA
    have v := congrArg (fun m : Measure ℝ => m A) h
    simp only [Measure.smul_apply, smul_eq_mul] at v
    apply (ENNReal.mul_right_inj (ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_ne_zero hl)) ENNReal.ofReal_ne_top).mp
    exact v.symm
  funext t
  have cont (Q : Matrix (Fin d) (Fin d) ℂ) : Continuous fun l => charFun (Ik Q l) t := by
    simp_rw [charFun_Ik]
    exact (swapBond d).continuous_phi_k xv_mem_L0 (xv_mem_L0 (q := Q)).1 t
  exact congrFun (Measure.eq_of_ae_eq (he.mono fun l hl => congrArg (fun m => charFun m t) hl)
    (cont q) (cont q')) k

end Kpz.Main
