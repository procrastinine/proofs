import Kpz.YangianCorrected.ReadCoefficients

/-!
# Reading products from the spin

The raising, lowering and diagonal coefficients give three linear
combinations of four products. The unit determinant identity gives
the fourth, even when the spin has only one parity.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open Kpz.Profile.Scatter (hs_smul hs_mul_left hs_mul_right hs_adjoint hs_sub)
open scoped Matrix.Norms.L2Operator Kronecker IsMulCommutative
namespace Kpz.Yangian.Corrected
open Fundamental Strings
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Spin
open Rotor
variable {ω : Type} [Fintype ω] [DecidableEq ω] {C : Type*} [CommRing C] [Algebra ℂ C]
  {R : Subalgebra ℂ C} {S : Cartesian (Mat ω)} {g : Block C}

theorem pauli_nonzero (v : Cartesian.Vector S S) (hn : S 2 ≠ 0) :
    pauli S 0 0 ≠ 0 ∧ pauli S 0 1 ≠ 0 ∧ pauli S 1 0 ≠ 0 := by
  have h : ⁅pauli S 0 1,pauli S 1 0⁆ ≠ 0 := by
    rw [pauli_lie v]
    change -(S 2)-S 2 ≠ 0
    rw [← neg_add',← two_smul ℂ]
    exact neg_ne_zero.mpr (smul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hn)
  exact ⟨hn,fun h' => h (by rw [h',zero_lie]),fun h' => h (by rw [h',lie_zero])⟩

theorem pauli_coefficients (v : Cartesian.Vector S S) (hn : S 2 ≠ 0) {x : Block C}
    (hs : x 0 0+x 1 1 ∈ R)
    (hr : Inside R (∑ k, ∑ l, x k l • extend C (pauli S k l))) : ∀ k l, x k l ∈ R := by
  obtain ⟨hd,he,hf⟩ := pauli_nonzero v hn
  have hde : ⁅pauli S 0 0,pauli S 0 1⁆ = -(pauli S 0 1) := by simp [pauli_lie v]
  have hdf : ⁅pauli S 0 0,pauli S 1 0⁆ = pauli S 1 0 := by simp [pauli_lie v]
  have h₁ : extend C (pauli S 1 1) = -extend C (pauli S 0 0) := by
    change extend C (-S 2) = -extend C (S 2)
    ext; simp
  simp only [Fin.sum_univ_two,h₁,smul_neg] at hr
  have hh : Inside R ((x 0 0-x 1 1) • extend C (pauli S 0 0)+x 0 1 • extend C (pauli S 0 1)+
      x 1 0 • extend C (pauli S 1 0)) := by
    rw [sub_smul]
    convert hr using 1
    abel
  obtain ⟨h₀,h₂,h₃⟩ := read_three hd he hf hde hdf hh
  have half (z : C) (hz : z+z ∈ R) : z ∈ R := by
    have := R.smul_mem hz (2:ℂ)⁻¹
    rwa [← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)] at this
  intro k l
  fin_cases k <;> fin_cases l
  · exact half _ (by convert R.add_mem hs h₀ using 1; abel)
  · exact h₂
  · exact h₃
  · exact half _ (by convert R.sub_mem hs h₀ using 1; abel)

theorem read_spin (v : Cartesian.Vector S S) (hn : S 2 ≠ 0)
    (hX : Scalar (Cartesian.basis S) (pauli S)) (A : Atlas (Cartesian.basis S))
    (hg : g 0 0*g 1 1-g 0 1*g 1 0 = 1) (hr : ∀ i j, Inside R (readAt A g (pauli S i j))) :
    ∀ i j k l, g i j*g k l ∈ R := by
  have hm (i j : Fin 2) : g i 0*sharp g 0 j+g i 1*sharp g 1 j ∈ R := by
    rw [← Fin.sum_univ_two (fun k => g i k*sharp g k j),← Matrix.mul_apply,(sharp_inv hg).1,Matrix.one_apply]
    split <;> simp
  have hh (i j k l : Fin 2) : g i k*sharp g l j ∈ R := by
    have h := hr i j
    rw [scalar_read A hg hX] at h
    exact pauli_coefficients v hn (x:=fun k l => g i k*sharp g l j) (hm i j) h k l
  intro i j k l
  have h (k l : Fin 2) := hh i k j l
  fin_cases k <;> fin_cases l
  · simpa [sharp_apply] using h 1 1
  · simpa [sharp_apply] using h 1 0
  · simpa [sharp_apply] using h 0 1
  · simpa [sharp_apply] using h 0 0

end Spin
end Kpz.Yangian.Corrected
