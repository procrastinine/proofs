import Kpz.Profile.WaveSquareLayer

/-!
# The dual flag and the inverse quotient
-/

noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

open Angular Angular.RankOne

variable {n l r : ℕ} {A B : Operator n} {U V : Group n}

def revFlag (U : Group n) : Group n := by
  refine ⟨U.val.submatrix id Fin.rev,mem_unitaryGroup_iff'.mpr ?_⟩
  rw [Matrix.star_eq_conjTranspose,conjTranspose_submatrix,← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    unit U,Matrix.submatrix_one Fin.rev Fin.rev_injective]

lemma revFlag_slit (U : Group n) (j : Fin n) :
    slit (revFlag U).val j = slit U.val j.rev := rfl

lemma full_screen (U : Group n) : screen U.val le_rfl = 1 := by
  have he : columns U.val le_rfl = U.val := rfl
  rw [screen,he,mul_eq_one_comm.mp (unit U)]

lemma revFlag_screen (U : Group n) {i : ℕ} (h : i ≤ n) :
    screen (revFlag U).val h = 1 - screen U.val (Nat.sub_le n i) := by
  induction i with
  | zero =>
    rw [full_screen U,sub_self]
    ext a b : 1
    simp [screen,Matrix.mul_apply]
  | succ i ih =>
    let j : Fin n := ⟨i,h⟩
    have h₁ := screen_step U.val j.rev
    have hv : j.rev.val = n - (i+1) := by simp [Fin.rev,j]
    have hu : j.rev.val+1 = n - i := by omega
    have ht : screen U.val (Nat.sub_le n i) =
        screen U.val (Nat.sub_le n (i+1)) + slit U.val j.rev := by
      have hk {a b : ℕ} (h : a=b) (ha : a ≤ n) (hb : b ≤ n) :
          screen U.val ha = screen U.val hb := by subst b; rfl
      rw [← hk hu j.rev.isLt,← hk hv j.rev.isLt.le]
      exact h₁
    rw [screen_step (revFlag U).val j,revFlag_slit,ih j.isLt.le,ht]
    abel

lemma revFlag_layer (U : Group n) (hl : l ≤ n) (hr : r ≤ n) :
    layer (revFlag U) hl hr = layer U (Nat.sub_le n r) (Nat.sub_le n l) := by
  rw [layer,layer,revFlag_screen,revFlag_screen]
  abel

lemma revFlag_tri (ht : (V.valᴴ * A * U.val).BlockTriangular id) :
    ((revFlag V).valᴴ * A⁻¹ᴴ * (revFlag U).val).BlockTriangular id := by
  have he : (revFlag V).valᴴ * A⁻¹ᴴ * (revFlag U).val =
      (U.valᴴ * A⁻¹ * V.val)ᴴ.submatrix Fin.rev Fin.rev := by
    simp only [revFlag,conjTranspose_submatrix,conjTranspose_mul,conjTranspose_conjTranspose]
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.submatrix_id_id,Matrix.mul_assoc]
  rw [he]
  intro i j h
  have hz : (U.valᴴ * A⁻¹ * V.val) j.rev i.rev = 0 :=
    reverse_tri ht (show i.rev < j.rev from Fin.rev_lt_rev.mpr h)
  rw [submatrix_apply,conjTranspose_apply,hz]
  exact star_zero _

lemma screen_eq_advance (ha : A.det ≠ 0)
    (ht : (V.valᴴ * A * U.val).BlockTriangular id) (hr : r ≤ n) :
    screen (advance A U).val hr = screen V.val hr := by
  have h₁ := move_supported ht
    (move_supported (reverse_tri (advance_tri ha U)) (screen_square (advance A U) hr))
  have h₂ := move_supported (advance_tri ha U)
    (move_supported (reverse_tri ht) (screen_square V hr))
  simp only [Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr ha)] at h₁ h₂
  have he := congrArg Matrix.conjTranspose h₂
  rw [conjTranspose_mul,screen_adjoint,screen_adjoint] at he
  exact h₁.symm.trans he

lemma revFlag_advance (ha : A.det ≠ 0) (U : Group n) (hl : l ≤ n) (hr : r ≤ n) :
    layer (advance A⁻¹ᴴ (revFlag U)) (Nat.sub_le n r) (Nat.sub_le n l) =
      layer (advance A U) hl hr := by
  have hd : A⁻¹.det ≠ 0 := by rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]; exact inv_ne_zero ha
  have he {k : ℕ} (hk : k ≤ n) :=
    screen_eq_advance (det_adjoint hd) (revFlag_tri (advance_tri ha U)) hk
  rw [layer,he,he,← layer,revFlag_layer]
  have hs {a b : ℕ} (h : a=b) (ha : a ≤ n) (hb : b ≤ n) :
      screen (advance A U).val ha = screen (advance A U).val hb := by subst b; rfl
  rw [layer,layer,hs (Nat.sub_sub_self hl) _ hl,hs (Nat.sub_sub_self hr) _ hr]


end Kpz.Profile.UniformColour.Certificate.Square.Rotation
