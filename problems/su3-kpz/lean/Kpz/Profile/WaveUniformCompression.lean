module

public import Kpz.Profile.WaveUniformMinor

/-!
# Bounding a minor by the top singular values

Rescaling the singular values by the last of the leading group makes
each member of the remaining group at most one. We remove the large
diagonal entries one at a time by affine interpolation, until the
whole diagonal matrix is contractive.
-/

@[expose] public section

noncomputable section

open Matrix Real Set
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {k n m : ℕ} {g : ℕ → ℝ}

lemma contraction_mul {A : Matrix (Fin k) (Fin n) ℂ} {B : Matrix (Fin n) (Fin m) ℂ}
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) : ‖A * B‖ ≤ 1 :=
  (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

private lemma compression_aux
    {A : Matrix (Fin k) (Fin n) ℂ} {B : Matrix (Fin n) (Fin k) ℂ}
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (g : ℕ → ℝ) (m : ℕ) (hm : m ≤ n)
    (h₁ : ∀ i < m, 0 ≤ g i) (v : Fin n → ℂ)
    (hv : ∀ i : Fin n, i.val < m → v i = (exp (g i.val) : ℂ))
    (ht : ∀ i : Fin n, m ≤ i.val → ‖v i‖ ≤ 1) :
    ‖(A * diagonal v * B).det‖ ≤ exp (∑ i ∈ Finset.range m, g i) := by
  induction m generalizing v with
  | zero =>
    have hd : ‖diagonal v‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ht i (Nat.zero_le _)
    simpa using det_contraction (contraction_mul (contraction_mul ha hd) hb)
  | succ m ih =>
    let j : Fin n := ⟨m,hm⟩
    have h₀ (x : ℂ) (hx : ‖x‖ ≤ 1) :
        ‖(A * diagonal (Function.update v j x) * B).det‖ ≤
          exp (∑ i ∈ Finset.range m, g i) := by
      apply ih (by omega) (fun i hi => h₁ i (by omega))
      · intro i hi
        rw [Function.update_of_ne (by intro h; subst i; exact lt_irrefl m hi)]
        exact hv i (by omega)
      intro i hi
      by_cases he : i = j
      · simpa [he] using hx
      have : i.val ≠ m := fun e => he (Fin.ext e)
      rw [Function.update_of_ne he]
      exact ht _ (by omega)
    have hp := h₀ 1 (by simp)
    have hn := h₀ (-1) (by simp)
    rw [compressed_update,one_smul] at hp
    rw [compressed_update,neg_smul,one_smul,← sub_eq_add_neg] at hn
    have he : Function.update v j (exp (g m) : ℂ) = v := by
      have hvj : v j = (exp (g m) : ℂ) := hv j (Nat.lt_succ_self m)
      rw [← hvj,Function.update_eq_self]
    have hd := det_large _ _ _ (Real.one_le_exp_iff.mpr (h₁ m (Nat.lt_succ_self m))) hp hn
    rw [← compressed_update,he] at hd
    simpa only [Finset.sum_range_succ,Real.exp_add] using hd

def stretches (n : ℕ) (g : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun i => (exp (g i.val) : ℂ)

lemma compression
    {A : Matrix (Fin k) (Fin n) ℂ} {B : Matrix (Fin n) (Fin k) ℂ}
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hg : AntitoneOn g (Iio n)) (hk : k ≤ n) :
    ‖(A * stretches n g * B).det‖ ≤ exp (∑ i ∈ Finset.range k, g i) := by
  let r := g (k-1)
  let v : Fin n → ℂ := fun i => (exp (g i.val-r) : ℂ)
  have he : stretches n g = (exp r : ℂ) • diagonal v := by
    rw [stretches,← Matrix.diagonal_smul]
    congr 1
    funext i
    dsimp only [v,Pi.smul_apply,smul_eq_mul]
    rw [← Complex.ofReal_mul,← Real.exp_add,add_sub_cancel]
  have h₁ : ∀ i < k, 0 ≤ g i - r :=
    fun i hi => sub_nonneg.mpr (hg (mem_Iio.mpr (by omega)) (mem_Iio.mpr (by omega)) (by omega))
  have ht (i : Fin n) (hi : k ≤ i.val) : ‖v i‖ ≤ 1 := by
    rw [show v i = (exp (g i.val-r) : ℂ) from rfl, Complex.norm_real,Real.norm_of_nonneg
      (Real.exp_pos _).le,Real.exp_le_one_iff]
    exact sub_nonpos.mpr (hg (mem_Iio.mpr (by omega)) (mem_Iio.mpr i.isLt) (by omega))
  rw [he,Matrix.mul_smul,Matrix.smul_mul,Matrix.det_smul,Fintype.card_fin,norm_mul,norm_pow,
    Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,← Real.exp_nat_mul]
  refine (mul_le_mul_of_nonneg_left
    (compression_aux ha hb _ k hk h₁ v (fun _ _ => rfl) ht) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    add_sub_cancel]

end Kpz.Profile.UniformColour.Certificate.Angular
