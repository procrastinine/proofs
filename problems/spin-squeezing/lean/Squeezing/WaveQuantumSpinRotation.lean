module

public import Squeezing.WaveQuantumSpinFlow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-!
# Equal component norms from the spin commutators
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset


namespace Spin
open NormedSpace
open Complex (I)
variable {T : Type*} [NormedRing T] [NormedAlgebra ℂ T]
local instance normedRealRotation : NormedAlgebra ℝ T := NormedAlgebra.restrictScalars ℝ ℂ T
variable [CompleteSpace T] [StarRing T] [CStarRing T] [StarModule ℂ T]
variable {s : ℝ} {X Y Z : T}

theorem rotation_norm (h : star Z = -Z)
    (hx : bracket X Z = Y) (hy : bracket Y Z = -X) : ‖X‖ = ‖Y‖ := by
  let W (u : ℝ) := Real.cos u • X+Real.sin u • Y
  have hw (u : ℝ) : HasDerivAt W (bracket (W u) Z) u := by
    have hb (x y : ℝ) : bracket (x • X + y • Y) Z = x • Y + y • (-X) := by
      apply Eq.trans _ (show x • bracket X Z + y • bracket Y Z = _ by rw [hx,hy])
      simp only [bracket,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_sub]
      abel
    rw [show bracket (W u) Z = _ from hb (Real.cos u) (Real.sin u),smul_neg,←neg_smul,add_comm]
    exact ((Real.hasDerivAt_cos u).smul_const X).add ((Real.hasDerivAt_sin u).smul_const Y)
  have hd (u : ℝ) : HasDerivAt (fun t => conjugate Z t (W t)) 0 u := by
    have hh := interaction_derivative Z 0 W (hw u)
    simp only [add_zero,bracket,zero_mul,mul_zero,sub_self] at hh
    exact hh
  have he := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) 0 (Real.pi/2)
  have hn := congrArg norm he
  simpa only [conjugate_norm h,W,Real.sin_zero,Real.cos_zero,Real.sin_pi_div_two,
    Real.cos_pi_div_two,one_smul,zero_smul,zero_add,add_zero] using hn

theorem spin_norm (hs : 0 < s) (hz : star Z = Z)
    (hx : bracket Z X = (I/(s:ℂ)) • Y) (hy : bracket Y Z = (I/(s:ℂ)) • X) :
    ‖X‖ = ‖Y‖ := by
  have he : (I*(s:ℂ))*(I/(s:ℂ)) = -1 := by
    have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    rw [mul_comm I (s:ℂ),mul_assoc,←mul_div_assoc,Complex.I_mul_I]
    field_simp
  have h (U : T) : bracket U ((I*(s:ℂ)) • Z) = (I*(s:ℂ)) • bracket U Z := by
    rw [bracket,bracket,mul_smul_comm,smul_mul_assoc,smul_sub]
  apply rotation_norm (Z:=(I*(s:ℂ)) • Z)
  · rw [star_smul,hz,Complex.star_def,map_mul,Complex.conj_I,Complex.conj_ofReal,neg_mul,neg_smul]
  · rw [h,show bracket X Z = -bracket Z X by exact (neg_sub _ _).symm,
      hx,smul_neg,smul_smul,he,neg_one_smul,neg_neg]
  rw [h,hy,smul_smul,he,neg_one_smul]

variable {ι : Type*} {A : Spins ι T}

theorem Triple.physical (h : Triple s A) (hh : ∀ i a, star (A i a) = A i a)
    (hb : ∀ i, ‖A i .x‖ ≤ 1) : Physical s A := by
  refine ⟨h,hh,fun i a => ?_⟩
  have hxy : ‖A i .x‖ = ‖A i .y‖ := spin_norm h.positive (hh i .z)
    (h.local_comm i .y) (h.local_comm i .x)
  have hyz : ‖A i .y‖ = ‖A i .z‖ := spin_norm h.positive (hh i .x)
    (h.local_comm i .z) (h.local_comm i .y)
  cases a
  · exact hb i
  · exact hxy.symm.le.trans (hb i)
  exact hyz.symm.le.trans (hxy.symm.le.trans (hb i))

end Spin
end Squeezing.WaveQuantum
