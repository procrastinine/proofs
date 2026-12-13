module

public import Monitored.PurityCovariance
public import Monitored.PauliLaw

/-!
# Reference states obtained by measuring a Pauli operator
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate

namespace Monitored.Purity

variable {I Ω : Type} [Fintype I] [Fintype Ω]
   {R : Matrix I I ℂ} {A : Ω → Matrix I I ℂ} {μ : Ω → ℝ} {h b : ℝ}

variable {J : Type} [Fintype J]

theorem weighted_right (z t : ℂ) (f g : Ω → ℂ) :
    weighted μ (fun i => f i * z * (g i * t)) = z*t * weighted μ (fun i => f i * g i) := by
  unfold weighted
  rw [Finset.mul_sum]
  exact sum_congr rfl fun i _ => by ring

omit [Fintype J] in
theorem Cov.right (C : Cov μ A R h b) (V : Matrix I J ℂ) (i j k l) :
    weighted μ (fun o => (A o * V) i j * (A o * V) k l) =
      (h:ℂ)*((R*V) i l * (R*V) k j - (b:ℂ)*(R*V) i j * (R*V) k l) := by
  rw [mul_comm ((R*V) i l)]
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, weighted_sum,
    weighted_right, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [C]
  ring

omit [Fintype J] in
theorem Cov.compress (C : Cov μ A R h b) (V : Matrix I J ℂ) :
    Cov μ (fun o => Vᴴ * A o * V) (Vᴴ * R * V) h b := by
  intro i j k l
  simp only [Matrix.mul_assoc]
  have he (M : Matrix I J ℂ) (x y : J) : (Vᴴ*M) x y =
      ∑ z, Vᴴ x z * M z y := Matrix.mul_apply
  simp only [he, Finset.sum_mul, Finset.mul_sum, weighted_sum, weighted_pair,
    ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [C.right]
  ring

open Monitored.Pauli

variable {P : Type} [DecidableEq I] [Fintype P] [DecidableEq P] [AddCommGroup P]
    (F : Frame I P)

def axisLaw (P : Type) [Fintype P] [DecidableEq P] [Zero P] (p : P) : ℝ :=
  if p = 0 then 0 else 1 / (Fintype.card P - 1 : ℝ)

theorem axis_sum (f : P → ℂ) :
    weighted (axisLaw P) f =
    ((∑ p, f p) - f 0) / ((Fintype.card P : ℂ) - 1) := by
  rw [weighted, ← sum_erase_add univ _ (mem_univ 0), ← sum_erase_add univ f (mem_univ 0)]
  simp only [axisLaw, ite_true, Complex.ofReal_zero, zero_mul, add_zero, add_sub_cancel_right,
    Finset.sum_div]
  refine sum_congr rfl fun p hp => ?_
  rw [ite_eq_right (mem_erase.mp hp).1]
  push_cast
  ring

theorem axis_cov (hd : 2 ≤ dim I) :
    Cov (axisLaw P) F.op (1 : Matrix I I ℂ) (dim I / (dim I ^ 2-1)) (1 / dim I) := by
  have h : (Fintype.card I : ℂ) ≠ 0 := by
    exact_mod_cast (show Fintype.card I ≠ 0 by unfold dim at hd; exact_mod_cast
      (show (Fintype.card I : ℝ) ≠ 0 by linarith))
  intro i j k l
  rw [axis_sum, F.complete, F.identity, F.size]
  have he : (if i = l ∧ j = k then (Fintype.card I : ℂ) else 0) =
      (Fintype.card I : ℂ) * (1 : Matrix I I ℂ) i l * (1 : Matrix I I ℂ) k j := by
    by_cases hi : i = l <;> by_cases hj : j = k <;>
      simp [Matrix.one_apply, hi, hj, eq_comm]
  rw [he]
  simp only [dim, Nat.cast_pow, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_natCast]
  field_simp

theorem involution_pos (M : Matrix I I ℂ) (hh : Mᴴ = M) (hs : M*M=1) :
    (1 + M).PosSemidef := by
  have he : ((1+M)ᴴ * (1+M)) = (1+M)+(1+M) := by
    rw [conjTranspose_add, conjTranspose_one, hh, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_add, Matrix.mul_one, hs, add_comm M]
  have h := (posSemidef_conjTranspose_mul_self (1+M)).smul (by norm_num : (0:ℝ) ≤ 1/2)
  rw [he, ← two_smul ℝ, smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),
    one_smul] at h
  exact h

theorem axis_split (V : Matrix I J ℂ) (hv : mass V = 1) (p : P) :
    Split (Vᴴ * V) (Vᴴ * F.op p * V) where
  state := posSemidef_conjTranspose_mul_self _
  unit := by rw [← mass_gram, hv, Complex.ofReal_one]
  herm := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      F.hermitian, Matrix.mul_assoc]
  plus := by
    simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one] using
      (involution_pos _ (F.hermitian p) (F.square p)).conjTranspose_mul_mul_same V
  minus := by
    have hp := involution_pos (-F.op p) (by simp [F.hermitian]) (by simp [F.square])
    rw [← sub_eq_add_neg] at hp
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one] using
      hp.conjTranspose_mul_mul_same V

omit [Fintype J] in
theorem axis_compressed (hd : 2 ≤ dim I) (V : Matrix I J ℂ) :
    Cov (axisLaw P) (fun p => Vᴴ * F.op p * V) (Vᴴ * V)
      (dim I / (dim I ^ 2-1)) (1 / dim I) := by
  simpa only [Matrix.mul_one] using (axis_cov F hd).compress V

theorem axis_drift [LinearOrder J] (hd : 2 ≤ dim I) (V : Matrix I J ℂ) (hv : mass V = 1) :
    mean (axisLaw P) (fun p => q (Vᴴ * V) (Vᴴ * F.op p * V)^2) / 2 ≤
      mean (axisLaw P) (fun p => gain (Vᴴ * V) (Vᴴ * F.op p * V) score) -
        dim I/(dim I^2-1)*drift (Vᴴ * V) := by
  have hh : 0 < dim I ^ 2-1 := by nlinarith
  apply (axis_compressed F hd V).binary_lower (axis_split F V hv)
    (by rw [← mass_gram, hv, Complex.ofReal_one]) (isHermitian_conjTranspose_mul_self _)
  intro p
  unfold axisLaw
  rw [F.size, Nat.cast_pow]
  split
  · exact le_rfl
  · exact div_nonneg zero_le_one hh.le

end Monitored.Purity
