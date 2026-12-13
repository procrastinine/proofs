module

public import Quench.Potts.Pressure.VacuumLine
public import Quench.Potts.RowImaginary

/-!
# An entire row and its endpoint derivative

The overall factor is chosen before diagonalization. It removes
the poles of the critical weight and exchanges the two linear
forms at reflected arguments.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Inversion Real Matrix

variable {J C : Type*} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
variable [Nonempty C] {s : Equiv.Perm J} {l : ℝ} {z : ℂ}

def amplitude (l : ℝ) (z : ℂ) := wave l z / wave l 1

def slopeCost (l : ℝ) := if l = 0 then (1 : ℝ) else l * cos l / sin l

def entireRow (C : Type*) [Fintype C] [DecidableEq C] (s : Equiv.Perm J) (l : ℝ) (z : ℂ) :=
  homogeneous C s (amplitude l (1-z)) (amplitude l z / (2 * (cos l : ℂ)))

theorem amplitude_diff (l : ℝ) : Differentiable ℂ (amplitude l) :=
  (wave_diff l).div_const _

theorem wave_one_ne (hl : 0 ≤ l) (hl' : l < π/2) : wave l 1 ≠ 0 := by
  simpa using wave_ne hl hl' (z := 0) (by simp [Inversion.strip])

theorem amplitude_one (hl : 0 ≤ l) (hl' : l < π/2) : amplitude l 1 = 1 :=
  div_self (wave_one_ne hl hl')

@[simp] theorem amplitude_zero (l : ℝ) : amplitude l 0 = 0 := by simp [amplitude]

theorem amplitude_star (l : ℝ) (z : ℂ) : amplitude l (star z) = star (amplitude l z) := by
  have he := wave_conjugate l 1
  rw [star_one] at he
  rw [amplitude, wave_conjugate, amplitude, star_div₀, ← he]

theorem amplitude_ne (hl : 0 ≤ l) (hl' : l < π/2) (hz : z ∈ Inversion.strip) :
    amplitude l (1-z) ≠ 0 :=
  div_ne_zero (wave_ne hl hl' hz) (wave_one_ne hl hl')

theorem amplitude_deriv (hl : 0 ≤ l) (hl' : l < π/2) :
    HasDerivAt (fun s : ℂ => amplitude l (1-s)) (-(slopeCost l:ℂ)) 0 := by
  by_cases h : l = 0
  · simp only [amplitude, wave, slopeCost, ite_eq_left h, div_one, Complex.ofReal_one]
    simpa using (hasDerivAt_id' (0:ℂ)).const_sub 1
  · have hs := sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hl (Ne.symm h)) (by linarith)
    have hd := ((hasDerivAt_id' (0:ℂ)).const_sub 1).const_mul (l:ℂ)
    have he := (Complex.hasDerivAt_sin _).comp _ hd
    unfold amplitude wave slopeCost
    simp only [ite_eq_right h]
    convert (he.div_const (Complex.sin ((l:ℂ)*1))) using 1
    · rfl
    simp
    ring

theorem clock_pos (hl : 0 ≤ l) (hl' : l < π/2) : 0 < clock l := by
  have hc := Inversion.cos_pos hl hl'
  unfold clock
  split
  · norm_num
  · rename_i h
    have hp := lt_of_le_of_ne hl (Ne.symm h)
    have hs := sin_pos_of_pos_of_lt_pi hp (show l < π by linarith)
    positivity

omit [DecidableEq J] [Nonempty C] in
theorem entireRow_eq (s : Equiv.Perm J) (hl : 0 ≤ l) (hl' : l < π/2)
    (hz : z ∈ Inversion.strip) :
    entireRow C s l z = amplitude l (1-z)^(2*Fintype.card J) • transfer C s (weight l z) := by
  rw [entireRow, homogeneous_transfer _ _ (amplitude_ne hl hl' hz)]
  have h : amplitude l z / (2*(cos l : ℂ)) / amplitude l (1-z) = weight l z := by
    rw [amplitude, amplitude, weight]
    have ha := wave_one_ne hl hl'
    have hb := wave_ne hl hl' hz
    have hc := Complex.ofReal_ne_zero.mpr (Inversion.cos_pos hl hl').ne'
    field_simp
  rw [h]

namespace RowLine

variable (L : RowLine C s)

def entireValue (l : ℝ) (z : ℂ) := L.value (entireRow C s l z)

omit [Nonempty C] in
theorem entire_diff (l : ℝ) : Differentiable ℂ (L.entireValue l) := by
  apply L.differentiable_value
  intro a b
  have h := amplitude_diff l
  simp only [entireRow, homogeneous, of_apply]
  refine Differentiable.fun_finsetProd fun i _ => ?_
  fun_prop

omit [Nonempty C] in
theorem entire_eq (hl : 0 ≤ l) (hl' : l < π/2) (hz : z ∈ Inversion.strip) :
    L.entireValue l z = amplitude l (1-z)^(2*Fintype.card J) *
      L.value (transfer C s (weight l z)) := by
  rw [entireValue, entireRow_eq _ hl hl' hz, L.value_smul]

omit [Nonempty C] in
theorem transfer_zero : L.value (transfer C s (0:ℂ)) = 1 := by
  rw [← Complex.ofReal_zero, transfer_ofReal, T_zero]
  have e : (1 : Matrix (J → C) (J → C) ℝ).map Complex.ofReal = 1 := by
    ext a b
    simp [Matrix.one_apply, apply_ite Complex.ofReal]
  rw [e, L.value_one]

omit [Nonempty C] in
theorem entire_zero (hl : 0 ≤ l) (hl' : l < π/2) : L.entireValue l 0 = 1 := by
  rw [L.entire_eq hl hl' (by simp [Inversion.strip])]
  simp [amplitude_one hl hl', weight, L.transfer_zero]

theorem entire_reflection (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2)
    (z : ℂ) : L.entireValue l (1-star z) =
      L.value ((shift s.symm).map Complex.ofReal) * star (L.entireValue l z) := by
  let D := 2 * (cos l : ℂ)
  have hD : D^2 = (Fintype.card C : ℂ) := by
    simpa [D, q] using congrArg Complex.ofReal hq.symm
  have hd : D ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (Inversion.cos_pos hl hl').ne')
  have hs : star D = D := by simp [D, ← Complex.cos_conj]
  have he := L.homogeneous_reflection hD hd (amplitude l (1-z)) (amplitude l z/D)
  rw [star_div₀, hs, mul_div_cancel₀ _ hd, ← amplitude_star, ← amplitude_star, star_sub, star_one] at he
  rw [entireValue, entireRow, sub_sub_cancel]
  exact he

theorem entire_one (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2) :
    L.entireValue l 1 = L.value ((shift s.symm).map Complex.ofReal) := by
  simpa [L.entire_zero hl hl'] using L.entire_reflection hq hl hl' 0

end RowLine

end Quench.Potts
end
