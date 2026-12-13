module

public import Quench.Massive.Alias

/-!
# Quadrature errors with the two leading aliases retained
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace Quench.Bethe.Massive

variable {n j : ℕ} {r a b : ℝ} {z c : ℂ}

def widthFactor (c : ℂ) := exp (π*|c.im|)

theorem widthFactor_pos (c : ℂ) : 0 < widthFactor c := exp_pos _

theorem widthFactor_le {B : ℝ} (hc : |c.im| ≤ B) : widthFactor c ≤ exp (π*B) :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc pi_pos.le)

theorem offset_im (n : ℕ) (c : ℂ) : (offset n c).im = c.im/2 := by
  simp [offset,div_eq_mul_inv,Complex.mul_im]

theorem harmonic_width (n : ℕ) (c : ℂ) (k : ℤ) :
    ‖harmonic k (offset n c)‖ ≤ widthFactor c ^ k.natAbs := by
  rw [harmonic_norm,offset_im,widthFactor,← exp_nat_mul,exp_le_exp]
  have h : (k.natAbs:ℝ) = |(k:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [h]
  have hm : -((k:ℝ)*c.im) ≤ |(k:ℝ)| * |c.im| := by rw [← abs_mul];exact neg_le_abs _
  linarith [mul_le_mul_of_nonneg_left hm pi_pos.le]

theorem geometric_tail {g : ℤ → ℂ} {B q : ℝ} (hs : HasSum g z)
    (hb : ∀ k : ℤ, ‖g k‖ ≤ B * q ^ k.natAbs)
    (h₀ : 0 ≤ q) (hq : q < 1) (j : ℕ) :
    ‖z + g 0 - ∑ k ∈ range j, (g k + g (-k))‖ ≤ 2*B*q^j*(1-q)⁻¹ := by
  have he : HasSum (fun i : ℕ => g (i+j:ℕ) + g (-(↑(i+j:ℕ)))) 
      (z + g 0 - ∑ k ∈ range j, (g k + g (-k))) := by
    rw [hasSum_nat_add_iff (f := fun i : ℕ => g i + g (-i)) j,sub_add_cancel]
    exact hs.nat_add_neg
  refine he.norm_le_of_bounded ((hasSum_geometric_of_lt_one h₀ hq).mul_left _) ?_
  intro i
  apply (norm_add_le _ _).trans
  apply (add_le_add (hb _) (hb _)).trans
  simp only [Int.natAbs_neg,Int.natAbs_natCast,pow_add]
  exact le_of_eq (by ring)

variable {h : ℤ → ℂ} {f : ℂ → ℂ} {B q : ℝ}

theorem alias_bound (n : ℕ) (c : ℂ) (hb : ∀ k : ℤ, ‖h k‖ ≤ B * q ^ k.natAbs) (k : ℤ) :
    ‖h (n*k) * harmonic k (offset n c)‖ ≤ B * (q^n * widthFactor c) ^ k.natAbs := by
  rw [norm_mul]
  apply (mul_le_mul (hb _) (harmonic_width n c k) (norm_nonneg _) ((norm_nonneg _).trans (hb _))).trans
  rw [Int.natAbs_mul,Int.natAbs_natCast,pow_mul,mul_pow,mul_assoc]

theorem quadrature (hn : 0 < n)
    (hs : ∀ i, HasSum (fun m => h m * harmonic m (node n c i)) (f (node n c i)))
    (hb : ∀ k : ℤ, ‖h k‖ ≤ B * q ^ k.natAbs) (h₀ : 0 ≤ q)
    (hq : q^n * widthFactor c < 1) :
    ‖average n c f - h 0‖ ≤ 2*B*(q^n * widthFactor c)*(1-q^n * widthFactor c)⁻¹ := by
  have hu := geometric_tail (aliasing hn hs) (alias_bound n c hb)
    (mul_nonneg (pow_nonneg h₀ _) (widthFactor_pos c).le) hq 1
  simpa [sub_eq_add_neg,add_assoc] using hu

theorem second_order (hn : 0 < n)
    (hs : ∀ i, HasSum (fun m => h m * harmonic m (node n c i)) (f (node n c i)))
    (hb : ∀ k : ℤ, ‖h k‖ ≤ B * q ^ k.natAbs) (h₀ : 0 ≤ q)
    (hq : q^n * widthFactor c < 1) :
    ‖average n c f - h 0 - (h n * harmonic 1 (offset n c) +
      h (-n) * harmonic (-1) (offset n c))‖ ≤
      2*B*(q^n * widthFactor c)^2*(1-q^n * widthFactor c)⁻¹ := by
  have hu := geometric_tail (aliasing hn hs) (alias_bound n c hb)
    (mul_nonneg (pow_nonneg h₀ _) (widthFactor_pos c).le) hq 2
  simp only [sum_range_succ,sum_range_zero,Nat.cast_zero,Nat.cast_one,neg_zero,
    mul_zero,mul_one,zero_add,harmonic_zero,mul_neg] at hu
  convert hu using 2
  ring

end Quench.Bethe.Massive
end
