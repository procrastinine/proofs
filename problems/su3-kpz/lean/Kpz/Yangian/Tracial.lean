import Kpz.Yangian.Divergence
import Kpz.Experiment.CountingComparison
import Kpz.CurrentBound.Gram

/-!
# Normalized trace and interval embeddings

The normalized trace is unchanged by a unital matrix algebra
embedding. We use this for interval inclusions, for two-site
operators placed on a bond and for single-site observables.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.Setting Kpz.Rows Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian

section Trace

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
lemma ntr_zero : ntr (0 : Matrix ι ι ℂ) = 0 := by simp [ntr]

lemma ntr_embedding [Nonempty ι] [Nonempty κ]
    (F : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (h1 : F 1 = 1)
    (hm : ∀ A B, F (A * B) = F A * F B) (M : Matrix ι ι ℂ) :
    ntr (F M) = ntr M := by
  let f : Module.Dual ℂ (Matrix ι ι ℂ) :=
    { toFun := fun A => ntr (F A)
      map_add' := fun A B => by rw [map_add, ntr_add]
      map_smul' := fun z A => by rw [map_smul, ntr_smul]; rfl }
  obtain ⟨A,hA⟩ := trace_dual f
  have he (X : Matrix ι ι ℂ) : A * X = X * A := by
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro Y
    rw [mul_assoc, ← hA, mul_assoc, trace_mul_comm X, mul_assoc, ← hA]
    change ntr (F (X * Y)) = ntr (F (Y * X))
    rw [hm, hm, ntr_mul_comm]
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  have hs : A = A i i • 1 := by
    ext j k
    have hh := congrFun (congrFun (he (single k i 1)) j) i
    rw [Matrix.mul_single_apply_same, mul_one] at hh
    by_cases h : j = k
    · subst j
      rw [Matrix.single_mul_apply_same, one_mul] at hh
      rw [Matrix.smul_apply, Matrix.one_apply_eq, hh, smul_eq_mul, mul_one]
    · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ h] at hh
      rw [Matrix.smul_apply, Matrix.one_apply_ne h, hh, smul_zero]
  have htr (X : Matrix ι ι ℂ) : ntr (F X) = A i i * trace X := by
    change f X = _
    rw [hA]
    conv_lhs => rw [hs, smul_mul_assoc, one_mul, trace_smul, smul_eq_mul]
  have hz := htr 1
  rw [h1, ntr_one, trace_one] at hz
  have hcard : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [htr, show A i i = (Fintype.card ι : ℂ)⁻¹ from
    mul_right_cancel₀ hcard (hz.symm.trans (inv_mul_cancel₀ hcard).symm)]
  rfl

/-- The normalized squared Hilbert--Schmidt norm. -/
def ms (M : Matrix ι ι ℂ) : ℝ := (ntr (Mᴴ * M)).re

lemma ms_nonneg (M : Matrix ι ι ℂ) : 0 ≤ ms M := re_ntr_conjTranspose_mul_self_nonneg M

lemma ms_pos {M : Matrix ι ι ℂ} (hm : M ≠ 0) : 0 < ms M :=
  re_ntr_conjTranspose_mul_self_pos M hm

lemma ms_zero : ms (0 : Matrix ι ι ℂ) = 0 := by simp [ms, ntr_zero]

lemma ms_eq_zero {M : Matrix ι ι ℂ} : ms M = 0 ↔ M = 0 :=
  ⟨fun he => eq_zero_of_re_ntr_conjTranspose_mul_self M he.le, fun h => h ▸ ms_zero⟩

lemma ms_sub (X Y : Matrix ι ι ℂ) :
    ms (X - Y) = ms X + ms Y - 2 * (ntr (Xᴴ * Y)).re := by
  have he : (ntr (Yᴴ * X)).re = (ntr (Xᴴ * Y)).re := by
    rw [← conjTranspose_conjTranspose Y, ← conjTranspose_mul, ntr_conjTranspose,
      Complex.star_def, Complex.conj_re]
    simp
  simp only [ms, conjTranspose_sub, sub_mul, mul_sub, ntr_sub, Complex.sub_re]
  rw [he]
  ring

lemma ms_add (X Y : Matrix ι ι ℂ) :
    ms (X + Y) = ms X + ms Y + 2 * (ntr (Xᴴ * Y)).re := by
  have he : (ntr (Yᴴ * X)).re = (ntr (Xᴴ * Y)).re := by
    rw [← conjTranspose_conjTranspose Y, ← conjTranspose_mul, ntr_conjTranspose,
      Complex.star_def, Complex.conj_re]
    simp
  simp only [ms, conjTranspose_add, add_mul, mul_add, ntr_add, Complex.add_re]
  rw [he]
  ring

lemma ms_sub_le (X Y : Matrix ι ι ℂ) : ms (X - Y) ≤ 2 * (ms X + ms Y) := by
  rw [ms_sub]
  have he := ms_nonneg (X + Y)
  rw [ms_add] at he
  linarith

lemma ms_I (X : Matrix ι ι ℂ) : ms (Complex.I • X) = ms X := by
  rw [ms, conjTranspose_smul, smul_mul_smul_comm,
    Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  rfl

end Trace

abbrev ChainOp (d n : ℕ) := Matrix (Cfg d n) (Cfg d n) ℂ

variable {d n m j : ℕ} [NeZero d]

omit [NeZero d] in
lemma ms_nrmA (X : ChainOp d n) : ms X = nrmA X ^ 2 := by
  rw [ms, nrmA, Real.sq_sqrt (by rw [← hn_sq]; positivity)]
  simp only [ntr, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, div_eq_inv_mul]

lemma ntr_pad (hj : j + m ≤ n) (X : ChainOp d m) :
    ntr (padL d 0 n j m X) = ntr X :=
  ntr_embedding _ (Kpz.Experiment.pad_identity hj 0) (padL_mul hj 0) X

lemma ms_pad (hj : j + m ≤ n) (X : ChainOp d m) :
    ms (padL d 0 n j m X) = ms X := by
  rw [ms, ← Kpz.Experiment.pad_adjoint, ← padL_mul hj, ntr_pad hj, ms]

lemma ntr_loc (j : Fin n) (A : One d) : ntr (loc j A) = ntr A :=
  ntr_embedding (locL j) (loc_one j) (fun X Y => (loc_mul_loc j X Y).symm) A

lemma ms_loc (j : Fin n) (A : One d) : ms (loc j A) = ms A := by
  rw [ms, conjTranspose_loc, loc_mul_loc, ntr_loc, ms]

lemma ntr_at {j : Fin n} {X : ChainOp d n} (hX : (siteMU j).Comm X) (A : One d) :
    ntr (X * loc j A) = ntr X * ntr A := by
  rw [ntr, trace_comm_loc j hX, ntr, ntr, Fintype.card_fin]
  ring

end Kpz.Yangian
