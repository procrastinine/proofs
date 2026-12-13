module

public import Squeezing.WaveQuantumSpin

@[expose] public section

/-!
# Exact equations of motion in a normed operator algebra
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

namespace Spin
open NormedSpace
open Complex (I)
variable {ι : Type*} [Fintype ι] {T : Type*} [NormedRing T] [NormedAlgebra ℂ T]
local instance : NormedAlgebra ℝ T := NormedAlgebra.restrictScalars ℝ ℂ T
variable [CompleteSpace T] [StarRing T] [CStarRing T] [StarModule ℂ T]
variable {s : ℝ} {A : Spins ι T} {G : Bonds ι}

structure Physical (s : ℝ) (A : Spins ι T) : Prop extends Triple s A where
  hermitian : ∀ i a, star (A i a) = A i a
  bounded : ∀ i a, ‖A i a‖ ≤ 1

omit [CompleteSpace T] [CStarRing T] in
theorem Physical.layer_star (h : Physical s A) (hg : Symmetric G) (a : Axis) :
    star (layer G A a) = layer G A a := by
  simp only [layer,component,star_sum,star_smul,Complex.star_def,Complex.conj_ofReal,
    star_mul,h.hermitian]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl (fun j _ => by rw [hg a i j])

omit [CompleteSpace T] [CStarRing T] in
theorem Physical.skew (h : Physical s A) (hg : Symmetric G) :
    star (generator s G A) = -generator s G A := by
  rw [generator,star_smul,star_add,star_add,h.layer_star hg,h.layer_star hg,h.layer_star hg,
    Complex.star_def,map_div₀,map_mul,map_neg,Complex.conj_ofReal,Complex.conj_I]
  simp only [map_ofNat,neg_mul,mul_neg,neg_div,neg_smul,neg_neg]

def conjugate (Z : T) (t : ℝ) :=
  (LinearMap.mulRight ℂ (evolve Z (-t))).comp (LinearMap.mulLeft ℂ (evolve Z t))

theorem evolve_unitary {Z : T} (h : star Z = -Z) (t : ℝ) :
    evolve Z t ∈ unitary T := by
  let _ : NormedAlgebra ℚ T := NormedAlgebra.restrictScalars ℚ ℂ T
  apply exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff]
  change star ((t:ℂ) • Z) = -((t:ℂ) • Z)
  rw [star_smul,Complex.star_def,Complex.conj_ofReal,h,smul_neg]

omit [CompleteSpace T] in
theorem evolve_star {Z : T} (h : star Z = -Z) (t : ℝ) :
    star (evolve Z t) = evolve Z (-t) := by
  change star (exp ((t:ℂ) • Z)) = exp (((-t:ℝ):ℂ) • Z)
  rw [star_exp,star_smul,Complex.star_def,Complex.conj_ofReal,h,smul_neg,Complex.ofReal_neg,
    neg_smul]

omit [CompleteSpace T] [StarRing T] [CStarRing T] [StarModule ℂ T] in
theorem conjugate_apply (Z Y : T) (t : ℝ) :
    conjugate Z t Y = evolve Z t * Y * evolve Z (-t) := rfl

theorem conjugate_norm {Z : T} (h : star Z = -Z) (t : ℝ) (Y : T) :
    ‖conjugate Z t Y‖ = ‖Y‖ := by
  rw [conjugate_apply]
  exact (CStarRing.norm_mul_coe_unitary _ ⟨_,evolve_unitary h (-t)⟩).trans
    (CStarRing.norm_coe_unitary_mul ⟨_,evolve_unitary h t⟩ _)

theorem conjugate_product {Z : T} (h : star Z = -Z) (t : ℝ) (U V : T) :
    conjugate Z t (U*V) = conjugate Z t U * conjugate Z t V := by
  have he := (Unitary.mem_iff.mp (evolve_unitary h t)).1
  rw [evolve_star h] at he
  simp only [conjugate_apply,mul_assoc]
  rw [←mul_assoc (evolve Z (-t)) (evolve Z t),he,one_mul]

def solution (s : ℝ) (G : Bonds ι) (A : Spins ι T) (t : ℝ) (i : ι) (a : Axis) :=
  conjugate (generator s G A) t (A i a)

omit [CompleteSpace T] [StarRing T] [CStarRing T] [StarModule ℂ T] in
theorem solution_zero (s : ℝ) (G : Bonds ι) (A : Spins ι T) (i : ι) (a : Axis) :
    solution s G A 0 i a = A i a := by
  rw [solution,conjugate_apply,neg_zero,evolve,zero_smul ℝ _,exp_zero,one_mul,mul_one]

theorem Physical.norm (h : Physical s A) (hg : Symmetric G) (t : ℝ) (i : ι) (a : Axis) :
    ‖solution s G A t i a‖ ≤ 1 := by
  rw [solution,conjugate_norm (h.skew hg)]
  exact h.bounded i a

theorem Physical.derivative (h : Physical s A) (hg : Symmetric G) (t : ℝ) (i : ι) (a : Axis) :
    HasDerivAt (fun u => solution s G A u i a) (velocity G (solution s G A t) i a) t := by
  let Z := generator s G A
  have hh := interaction_derivative (u:=t) (0:T) Z (fun _ => A i a)
    (by simp only [bracket,mul_zero,zero_mul,sub_self]; exact hasDerivAt_const _ _)
  rw [zero_add,show bracket Z (A i a) = velocity G A i a from h.velocity hg _ _] at hh
  change HasDerivAt (fun u => solution s G A u i a) (conjugate Z t (velocity G A i a)) t at hh
  have he : conjugate Z t (velocity G A i a) = velocity G (solution s G A t) i a := by
    simp only [velocity,force,jordan,solution,map_sub,map_sum,map_smul,map_add,
      conjugate_product (h.skew hg),Z]
  rw [he] at hh
  exact hh

end Spin
end Squeezing.WaveQuantum
