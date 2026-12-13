module

public import Quench.Three.Characters.FourAlgebra
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Tactic.Linarith

/-!
# The phases from the three-state offsets

A shift by the vacuum energy subtracts one thirtieth in each
chirality. The resulting translation phases satisfy the hypotheses
of the four-phase algebra.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Complex
namespace Quench.Potts.Three.Modular

open FourPhase

def number : Index → ℤ := ![-1,11,1,19]

def rho (i : Index) : ℝ := number i / 30

def phase (k : ℤ) : ℂ := exp ((k:ℂ) / 30 * (2 * Real.pi * I))

theorem phase_ne (k : ℤ) : phase k ≠ 0 := exp_ne_zero _

theorem phase_add (k l : ℤ) : phase (k+l) = phase k * phase l := by
  rw [phase,phase,phase,Int.cast_add,add_div,add_mul,exp_add]

theorem phase_pow (k : ℤ) (n : ℕ) : phase k ^ n = phase (n*k) := by
  rw [phase,phase,← exp_nat_mul]
  push_cast
  congr 1
  ring

theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_half : phase 15 = -1 := by
  unfold phase
  push_cast
  rw [show (15:ℂ)/30*(2*Real.pi*I) = Real.pi*I by ring,exp_pi_mul_I]

theorem phase_eq {k l : ℤ} : phase k = phase l ↔ ∃ j : ℤ, k = l+30*j := by
  rw [phase,phase,exp_eq_exp_iff_exists_int]
  refine exists_congr fun j => ?_
  rw [← add_mul]
  have hp : 2 * (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero
    (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  constructor
  · intro h
    have he := mul_right_cancel₀ hp h
    exact_mod_cast (show (k:ℂ) = l+30*j by linear_combination 30*he)
  intro h
  rw [h]
  push_cast
  ring

theorem phase_number_injective : Function.Injective (fun i => phase (number i)) := by
  intro i j h
  obtain ⟨k,hk⟩ := phase_eq.mp h
  fin_cases i <;> fin_cases j <;> norm_num [number] at hk ⊢ <;> omega

theorem phase_pair (i j : Index) (h : i ≠ j) :
    phase (number i)*phase (number j) ≠ -1 := by
  rw [← phase_add,← phase_half]
  intro he
  obtain ⟨k,hk⟩ := phase_eq.mp he
  fin_cases i <;> fin_cases j <;> norm_num [number] at hk <;> omega

theorem phase_sixth (i : Index) : phase (number i)^6 ≠ 1 := by
  rw [phase_pow,← phase_zero]
  intro he
  obtain ⟨k,hk⟩ := phase_eq.mp he
  fin_cases i <;> norm_num [number] at hk <;> omega

def phases : Phases ℂ where
  z i := phase (number i)
  ne _ := phase_ne _
  inj := phase_number_injective
  prod := by
    rw [(show Four 0 1 2 3 by decide).prod,← phase_add,← phase_add,← phase_add,
      ← phase_zero,phase_eq]
    exact ⟨1,by decide⟩
  pair := phase_pair
  sixth := phase_sixth

theorem phases_eq (i : Index) :
    phases.z i = exp ((rho i : ℂ)*(2*Real.pi*I)) := by
  simp only [phases,phase,rho,ofReal_div,ofReal_intCast,ofReal_ofNat]

theorem phase_star (k : ℤ) : star (phase k) = (phase k)⁻¹ := by
  simp only [phase,star_def,← exp_conj,← exp_neg,map_mul,map_div₀,map_ofNat,map_intCast,
    conj_ofReal,conj_I,mul_neg]

end Quench.Potts.Three.Modular
end
