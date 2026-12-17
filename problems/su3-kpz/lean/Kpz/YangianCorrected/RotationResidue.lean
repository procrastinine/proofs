import Kpz.YangianCorrected.RotationAction

/-!
# The error after moving the full spin to the physical side

The order-one term from the local corrections is divided by the
register size. The same factor multiplies the difference between
the initial and final auxiliary spins in the cross product.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric.Rotation

open Fundamental Fundamental.Braid PowerSeries Cartesian
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable {s p : ℕ} {z : ℂ} {K D b : ℝ}
open Metric

variable {T Q Z : Cartesian A} {U : Aˣ}

def normal (s : ℕ) (T : Cartesian A) := (s:ℂ)⁻¹ • T

lemma apply_equation (s : ℕ) (U : Aˣ) (T Q Z : Cartesian A) (z : ℂ) (i : Fin 3) :
    (↑U⁻¹:A) * equation s T Q Z U z i =
    (act U Q - Q + (z * (s:ℂ)⁻¹) •
      (turn (act U T) (act U Q) + turn T Q - (act U Z - Z))) i := by
  rw [← act_turn]
  simp only [equation,turn,LinearMap.coe_mk,AddHom.coe_mk,act,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,add_mul,mul_add,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,smul_smul,
    smul_neg,mul_neg,← mul_assoc,Units.inv_mul,one_mul,smul_sub,smul_add]
  abel

lemma Conserves.identity (h : Conserves U T Q) (s : ℕ) (Z : Cartesian A)
    (z : ℂ) (i : Fin 3) :
    residue (normal s T) Q (change T U) z i =
      (↑U⁻¹:A) * equation s T Q Z U z i +
        (z * (s:ℂ)⁻¹) • (turn (change T U) (act U Q) + (act U Z - Z)) i := by
  rw [apply_equation,← h.transfer]
  have he : change T U + (2:ℂ) • Q = act U Q + Q := by
    rw [h.transfer,two_smul];abel
  have hf : turn (change T U) (act U Q) =
      turn T (act U Q) - turn (act U T) (act U Q) := by rw [change,turn_sub]
  rw [residue,he,normal,turn_smul,map_add,hf]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_smul,smul_sub,smul_add]
  abel

def Bounded (U : Aˣ) (D : ℝ) := ‖(U:A)‖ ≤ D ∧ ‖(↑U⁻¹:A)‖ ≤ D

omit [NormedAlgebra ℂ A] in
lemma Bounded.inv (h : Bounded U D) : Bounded U⁻¹ D :=
  ⟨h.2,by rw [inv_inv];exact h.1⟩

omit [NormedAlgebra ℂ A] in
lemma Bounded.mul {V : Aˣ} {E : ℝ} (h : Bounded U D) (h' : Bounded V E) :
    Bounded (U*V) (D*E) := by
  have hd := (norm_nonneg _).trans h.1
  have he := (norm_nonneg _).trans h'.1
  constructor
  · exact (norm_mul_le ..).trans (mul_le_mul h.1 h'.1 (norm_nonneg _) hd)
  · rw [_root_.mul_inv_rev,mul_comm D E]
    exact (norm_mul_le ..).trans (mul_le_mul h'.2 h.2 (norm_nonneg _) he)

lemma Bounded.action (h : Bounded U D) (X : Cartesian A) :
    ‖act U X‖ ≤ D^2*‖X‖ := by
  have hd := (norm_nonneg _).trans h.1
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  show ‖(↑U⁻¹:A) * X i * (U:A)‖ ≤ _
  refine (norm_mul_le ..).trans ?_
  exact (mul_le_mul ((norm_mul_le ..).trans
    (mul_le_mul h.2 (norm_le_pi_norm _ _) (norm_nonneg _) hd)) h.1
      (norm_nonneg _) (by positivity)).trans_eq (by ring)

lemma Bounded.change_le (h : Bounded U D) (hc : Conserves U T Q) :
    ‖change T U‖ ≤ (D^2+1)*‖Q‖ := by
  rw [hc.transfer,add_mul,one_mul]
  exact (norm_sub_le ..).trans (add_le_add (h.action _) le_rfl)

lemma Bounded.two (h : Bounded U 2) (hQ : ‖Q‖ ≤ K) :
    ‖act U Q‖ ≤ 4*K :=
  (h.action Q).trans (by norm_num;gcongr)

theorem residue_le (hs : 0 < s) (hu : Bounded U 2)
    (hc : Conserves U T Q) (hK : 1 ≤ K) (hQ : ‖Q‖ ≤ K)
    (hZ : ‖Z‖ ≤ K) (hz : ‖z‖ ≤ 1)
    (he : ∀ i, ‖equation s T Q Z U z i‖ ≤ 24*K/s) :
    ‖residue (normal s T) Q (change T U) z‖ ≤ 93*K^2/s := by
  have hk := zero_le_one.trans hK
  have hD : ‖change T U‖ ≤ 5*K := (hu.change_le hc).trans (by norm_num;gcongr)
  have ha := hu.two hQ
  have hb := hu.two hZ
  have h₁ : ‖turn (change T U) (act U Q) + (act U Z-Z)‖ ≤ 45*K^2 := by
    refine (norm_add_le ..).trans ((add_le_add ((cross_bound ..).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hD (by norm_num)) ha (norm_nonneg _)
        (by positivity))) ((norm_sub_le ..).trans (add_le_add hb hZ))).trans ?_)
    nlinarith
  have h₂ : ‖z * (s:ℂ)⁻¹‖ ≤ (s:ℝ)⁻¹ := by
    rw [norm_mul,norm_inv,Complex.norm_natCast]
    exact mul_le_of_le_one_left (by positivity) hz
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [hc.identity s Z]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul]
  refine (add_le_add
    ((norm_mul_le ..).trans (mul_le_mul hu.2 (he i) (norm_nonneg _) (by norm_num)))
    (mul_le_mul h₂ ((norm_le_pi_norm _ _).trans h₁) (norm_nonneg _) (by positivity))).trans ?_
  have hh : 0 < (s:ℝ) := by positivity
  field_simp
  nlinarith

end Kpz.Yangian.Corrected.Symmetric.Rotation

