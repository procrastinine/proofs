module

public import Quench.Potts.Angles
public import Mathlib.Data.Matrix.Basic

/-!
# Commuting Potts transfers and their transposes

A constant pair of weight lists gives a commuting family without any restriction
on the number of colours. Transposition reverses the staggering and replaces
a weight r by 1 / (q r).
-/

@[expose] public section
noncomputable section

open Finset Matrix Real
namespace Quench.Potts

variable {C J : Type*} [Fintype C] [DecidableEq C] [Fintype J] [DecidableEq J]

def T (s : Equiv.Perm J) (r : ℝ) : Matrix (J → C) (J → C) ℝ :=
  row s (fun _ => r) (fun _ => r)

private theorem T_swap (s : Equiv.Perm J) {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    (T s t * T s r : Matrix (J → C) (J → C) ℝ) = T s r * T s t := by
  have hq : 0 ≤ q C := Nat.cast_nonneg _
  have ht := hr.trans hrt
  have h : 0 < 1 + q C * r + q C * r * t := by positivity
  let d := (t - r) / (1 + q C * r + q C * r * t)
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hrt) h.le
  have he : Step (q C) d r t := by
    rw [Step, show d = _ from rfl, div_mul_cancel₀ _ h.ne']
    ring
  exact exchange s (u := fun _ => r) (v := fun _ => r) (u' := fun _ => t)
    (v' := fun _ => t) hd (fun _ => he) (fun _ => he)

theorem T_commute (s : Equiv.Perm J) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    (T s t * T s r : Matrix (J → C) (J → C) ℝ) = T s r * T s t := by
  rcases le_total r t with h | h
  · exact T_swap s hr h
  · exact (T_swap s ht h).symm

/-- Inverse translation, so the translated matrix has row b taken at b ∘ s. -/
def shift (s : Equiv.Perm J) : Matrix (J → C) (J → C) ℝ :=
  fun b a => if b ∘ s = a then 1 else 0

theorem shift_mul (s : Equiv.Perm J) (X : Matrix (J → C) (J → C) ℝ) (b a : J → C) :
    (shift s * X : Matrix (J → C) (J → C) ℝ) b a = X (b ∘ s) a := by
  simp [Matrix.mul_apply, shift, ite_mul]

omit [Fintype C] [DecidableEq C] [Fintype J] [DecidableEq J] in
private theorem shift_eq (s : Equiv.Perm J) (c a : J → C) :
    c ∘ s = a ↔ c = a ∘ s.symm := by
  constructor
  · rintro rfl
    ext i
    simp
  · rintro rfl
    ext i
    simp

theorem mul_shift (s : Equiv.Perm J) (X : Matrix (J → C) (J → C) ℝ) (b a : J → C) :
    (X * shift s : Matrix (J → C) (J → C) ℝ) b a = X b (a ∘ s.symm) := by
  simp [Matrix.mul_apply, shift, shift_eq s, mul_ite]

omit [Fintype C] [DecidableEq J] in
theorem shift_transpose (s : Equiv.Perm J) :
    (shift s : Matrix (J → C) (J → C) ℝ)ᵀ = shift s.symm := by
  ext b a
  simp only [Matrix.transpose_apply, shift, shift_eq s, eq_comm]

theorem shift_inverse (s : Equiv.Perm J) :
    (shift s * shift s.symm : Matrix (J → C) (J → C) ℝ) = 1 := by
  ext b a
  rw [shift_mul, Matrix.one_apply]
  simp [shift, Function.comp_def]

theorem T_shift (s : Equiv.Perm J) (r : ℝ) :
    (shift s * T s r : Matrix (J → C) (J → C) ℝ) = T s r * shift s := by
  ext b a
  rw [shift_mul, mul_shift]
  unfold T row
  conv_rhs => rw [← Equiv.prod_comp s]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

theorem T_transpose (s : Equiv.Perm J) {r t : ℝ} (hrt : q C * r * t = 1) :
    (T s r : Matrix (J → C) (J → C) ℝ)ᵀ =
      (q C * r ^ 2) ^ (Fintype.card J) • (shift s * T s t) := by
  ext b a
  rw [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, shift_mul]
  unfold T row
  simp only [Function.comp_apply, prod_mul_distrib]
  rw [Equiv.prod_comp s (fun i => 1 + q C * t * δ (a i) (b i))]
  rw [← prod_mul_distrib, ← prod_mul_distrib, ← card_univ, ← prod_const, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [δ_symm (b i), δ_symm (b (s i))]
  have h₁ : δ (a i) (b i) + r = r * (1 + q C * t * δ (a i) (b i)) := by
    linear_combination -δ (a i) (b i) * hrt
  have h₂ : 1 + q C * r * δ (a i) (b (s i)) =
      q C * r * (δ (a i) (b (s i)) + t) := by
    linear_combination -hrt
  rw [h₁, h₂]
  ring

theorem angle_transpose (s : Equiv.Perm J) {l x : ℝ}
    (hq : q C = (2 * cos l)^2) (hl : 0 ≤ l) (h : l < π/2)
    (hx : 0 < x) (hx' : x < 1) :
    (T s (angle l x) : Matrix (J → C) (J → C) ℝ)ᵀ =
      (q C * angle l x ^ 2) ^ (Fintype.card J) • (shift s * T s (angle l (1-x))) :=
  T_transpose s (hq.symm ▸ complementary hl h hx hx')

/-- Commutation with every transposed transfer, including normality. -/
theorem T_commute_transpose (s : Equiv.Perm J) {r t : ℝ}
    (hr : 0 < r) (ht : 0 ≤ t) [Nonempty C] :
    ((T s r)ᵀ * T s t : Matrix (J → C) (J → C) ℝ) = T s t * (T s r)ᵀ := by
  have hq : 0 < q C := Nat.cast_pos.mpr Fintype.card_pos
  have hp : 0 < q C * r := by positivity
  rw [T_transpose s (mul_inv_cancel₀ hp.ne'), Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc, T_commute s ht (inv_nonneg.mpr hp.le), ← Matrix.mul_assoc, T_shift,
    Matrix.mul_assoc]

end Quench.Potts
end
