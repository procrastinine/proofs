module

public import Quench.Potts.Marks.BoxLine

/-!
# The diagonal contribution of any eigenstate to a box variance

Averaging over the circumference allows one to retain any chosen
diagonal. On the vacuum line this compares a torus mean to its
infinite-cylinder counterpart.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus.BoxMark

open Matrix Heat
variable {C : Type*} {j n m t a b : ℕ} {r c d l : ℝ} {P : Bulk l}
variable [Fintype C] [DecidableEq C] {k h : ℕ} (Y : BoxMark C j)
local notation "w₀" => weight (scale P) (bond l)
local notation "Z" => unmarked C (scale P) (bond l)
variable [NeZero n] [NeZero m]

theorem line_period (P : Bulk l) (i : Fin m) :
    Y.line P n n i = intervalMean n (Y.pair P i) := by
  have he (p : Fin n) :
      intervalMean n (fun q => Y.pair P i (Fin.ofNat n q.val - Fin.ofNat n p.val)) =
        intervalMean n (Y.pair P i) := by
    simp only [intervalMean,Fin.ofNat_val_eq_self,sub_eq_add_neg]
    exact congrArg ((n:ℝ)⁻¹ * ·) (Equiv.sum_comp (Equiv.addRight (-p)) (Y.pair P i))
  simp only [line,he,intervalMean_const]

theorem global_line (P : Bulk l) {x : ℝ}
    (hp : ∀ (i : Fin m) (p : Fin n), 0 ≤ Y.pair P i p)
    (hl : ∀ i : Fin m, j < i.val → j + i.val < m → x ≤ Y.line P n n i) :
    ((m-(2*j+1):ℕ):ℝ) / m * x ≤ Y.global P n m := by
  let f (a : Fin (m-(2*j+1))) : Fin m := ⟨j+1+a.val,by omega⟩
  have he : (∑ _a : Fin (m-(2*j+1)), x) ≤ ∑ i : Fin m, Y.line P n n i := by
    refine sum_le_sum_of_injOn f ?_ (fun _ _ => mem_univ _)
      (fun a _ => hl _ (by dsimp [f];omega) (by dsimp [f];omega))
      (fun i _ _ => Y.line_nonneg _ hp _)
    intro a _ b _ h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h : j+1+a.val=j+1+b.val))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,line_period] at he
  rw [global,div_eq_inv_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

variable [Nonempty C] (D : Calibrated C P) {S : RowSpectrum C n}

def diagonal (P : Bulk l) (S : RowSpectrum C n) (a : Fin n → C) :=
  (S.boxEntry P Y a a).re / growth C P n ^ (j+1)

include D

theorem diagonal_entry (S : RowSpectrum C n) (a : Fin n → C) :
    S.boxEntry P Y a a = (Y.diagonal P S a : ℂ) * (growth C P n:ℂ)^(j+1) := by
  have he : (S.boxEntry P Y a a).im = 0 := by
    have hh := congrArg Complex.im (S.box_swap D Y a a)
    rw [Complex.star_def,Complex.conj_im] at hh
    linarith
  rw [diagonal,← Complex.ofReal_pow,← Complex.ofReal_mul,
    div_mul_cancel₀ _ (pow_pos (growth_pos D n) _).ne']
  exact Complex.ext rfl (by rw [Complex.ofReal_im,he])

theorem diagonal_center (ho : S.Orthonormal) {a : Fin n → C}
    (ha : S.base P a = growth C P n) (c : ℝ) :
    (Y.center c).diagonal P S a = Y.diagonal P S a - c := by
  rw [diagonal,ho.box_center D,ha,ite_eq_left rfl,mul_one,← Complex.ofReal_pow,
    ← Complex.ofReal_mul,Complex.sub_re,Complex.ofReal_re,sub_div,
    mul_div_cancel_right₀ _ (pow_pos (growth_pos D n) _).ne']
  rfl

omit [NeZero m] in
theorem diagonal_weight {a : Fin n → C} (ha : S.base P a = growth C P n)
    (i : Fin m) (hi : j < i.val) (hm : j+i.val < m) :
    S.boxWeight P Y (i.val-(j+1)) (m-i.val-(j+1)) a a =
      growth C P n ^ m * Y.diagonal P S a ^ 2 := by
  rw [RowSpectrum.boxWeight,ha,Y.diagonal_entry D,norm_mul,norm_pow,
    Complex.norm_of_nonneg (growth_pos D n).le,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs]
  have he : m-i.val-(j+1)+(i.val-(j+1))+(j+1)*2 = m := by omega
  rw [mul_comm (Y.diagonal P S a ^ 2),← mul_assoc,← pow_mul,← pow_add,← pow_add,he]

theorem global_diagonal (ho : S.Orthonormal) {a : Fin n → C}
    (ha : S.base P a = growth C P n)
    (hp : ∀ (i : Fin m) (p : Fin n), 0 ≤ Y.pair P i p) :
    ((m-(2*j+1):ℕ):ℝ) / m * (growth C P n ^ m * Y.diagonal P S a ^ 2) ≤ Y.global P n m := by
  refine Y.global_line P hp
    fun i hi hm => ?_
  rw [← Y.diagonal_weight D ha i hi hm]
  exact ho.line_diagonal_lower D _ _ hi hm a

end Quench.Potts.SpinTorus.BoxMark
