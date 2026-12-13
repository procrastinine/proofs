module

public import Quench.Matrices.GramBlock

/-!
# Cancelling the common exterior of two rings
-/

@[expose] public section
noncomputable section

open Filter Topology
namespace Quench.Heat

open Finset Matrix
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X] {A : Matrix X X ℝ} {W : Matrix X X ℂ}
    {m l k n : ℕ} {r : ℝ}


namespace Peak

variable (P : Peak A)

theorem block_scale (W : Matrix X X ℂ) (m l : ℕ) :
    (P.high ^ m : ℝ) * blockRatio A W m l =
    trace (W * (P.normalized ^ l).map Complex.ofReal) /
      ((trace (P.normalized ^ (m + l)) : ℝ) : ℂ) := by
  have he : (P.normalized ^ l).map Complex.ofReal =
      (P.high⁻¹ ^ l : ℝ) • (A ^ l).map Complex.ofReal := by
    rw [normalized,smul_pow]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      Complex.real_smul]
  rw [blockRatio, P.original, he, Matrix.mul_smul, trace_smul, Complex.real_smul]
  push_cast
  rw [pow_add,inv_pow]
  have hp : (P.high:ℂ) ≠ 0 := by exact_mod_cast P.high_pos.ne'
  field_simp

theorem block_center (W : Matrix X X ℂ) (m l : ℕ) :
    ‖(P.high ^ m : ℝ) * blockRatio A W m l - P.blockEntry W P.index‖ ≤
      2 * P.excess l * Real.sqrt ‖trace (W * Wᴴ)‖ := by
  let d := trace (P.normalized ^ (m+l))
  let a := trace (W * (P.normalized ^ l).map Complex.ofReal)
  let b := P.blockEntry W P.index
  let c := Real.sqrt ‖trace (W * Wᴴ)‖
  have hd : 1 ≤ d := P.trace_lower _
  have hd' := zero_lt_one.trans_le hd
  have he : ‖a-b‖ ≤ P.excess l * c := P.block_exterior W l
  have hc : ‖b * ((d:ℂ)-1)‖ ≤ P.excess l * c := by
    rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hd), mul_comm, show d = _ from P.partition _,
      add_sub_cancel_left]
    exact mul_le_mul (P.excess_antitone (by omega)) (P.block_entry_le W _)
      (norm_nonneg _) (P.excess_nonneg _)
  rw [P.block_scale]
  change ‖a/(d:ℂ)-b‖ ≤ _
  rw [div_sub' (by exact_mod_cast hd'.ne' : (d:ℂ) ≠ 0),norm_div,Complex.norm_real,
    Real.norm_of_nonneg hd'.le,div_le_iff₀ hd']
  refine le_trans ?_ (le_mul_of_one_le_right
    (mul_nonneg (mul_nonneg zero_le_two (P.excess_nonneg _)) (Real.sqrt_nonneg _)) hd)
  rw [show a-d*b = a-b-b*((d:ℂ)-1) by ring]
  exact (norm_sub_le _ _).trans ((add_le_add he hc).trans_eq (by unfold c; ring))

theorem block_glue (W : Matrix X X ℂ) (m : ℕ) (he : P.excess (2*m) ≤ 1) :
    Real.sqrt ‖trace (W * Wᴴ)‖ ≤ P.high^m * Real.sqrt
      (2 * ‖trace (W * Wᴴ)‖ / trace (A^(2*m))) := by
  have hp := P.high_pos
  have ht := P.original_pos (2*m)
  have hc : trace (A ^ (2*m)) ≤ (P.high^m) ^ 2 * 2 := by
    rw [P.original, P.partition, Nat.mul_comm 2 m, pow_mul]
    exact mul_le_mul_of_nonneg_left (by rw [Nat.mul_comm]; linarith) (by positivity)
  refine (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc,le_div_iff₀ ht]
  refine (mul_le_mul_of_nonneg_left hc (norm_nonneg _)).trans_eq ?_
  ring

variable {l' : ℕ}

theorem block_cut (he : P.excess (2*m) ≤ r) (hr : r ≤ 1)
    (hl : 2*m ≤ l) (hl' : 2*m ≤ l') (W : Matrix X X ℂ) :
    ‖blockRatio A W m l - blockRatio A W m l'‖ ≤
      4 * r * Real.sqrt (2 * ‖trace (W * Wᴴ)‖ / trace (A ^ (2*m))) := by
  have hp := pow_pos P.high_pos m
  have h₁ := P.block_center W m l
  have h₂ := P.block_center W m l'
  have ht := norm_sub_le_norm_sub_add_norm_sub
    ((P.high ^ m : ℝ) * blockRatio A W m l) (P.blockEntry W P.index)
    ((P.high ^ m : ℝ) * blockRatio A W m l')
  rw [norm_sub_rev (P.blockEntry W P.index) ((P.high ^ m : ℝ) * blockRatio A W m l'), ← mul_sub, norm_mul,
    Complex.norm_real,Real.norm_of_nonneg hp.le] at ht
  apply (mul_le_mul_iff_right₀ hp).mp
  refine (ht.trans (add_le_add h₁ h₂)).trans ?_
  rw [← add_mul, ← mul_add, mul_left_comm (P.high^m) (4*r)]
  apply mul_le_mul _ (P.block_glue W m (he.trans hr)) (Real.sqrt_nonneg _)
    (mul_nonneg (by norm_num) ((P.excess_nonneg _).trans he))
  linarith [P.excess_antitone hl,P.excess_antitone hl']

end Peak

end Quench.Heat
end
