module

public import Quench.Bethe.Swap

/-!
# The isotropic arrow Hamiltonian on a doubled ring

Each unlike pair contributes minus two times the sum of the
identity and a signed swap, in addition to the common scalar shift. The swap
across the seam changes sign for phase one.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe.Four

open Matrix Potts FK.Network.Fourier
open scoped Classical

variable {n : ℕ}

def oddHop (j : Fin n) : Matrix (Half n) (Half n) ℝ :=
  fun y z => if vertical y.1 j = 0 then δ y z + δ (odd y.1 j) z.1 else 0

def evenHop (r : ℝ) (j : Fin n) : Matrix (Half n) (Half n) ℝ :=
  fun y z => if horizontal y.1 j = 0 then δ y z + r * δ (even y.1 j) z.1 else 0

theorem odd_symm (j : Fin n) (y z : Half n) : oddHop j y z = oddHop j z y := by
  have he : odd y.1 j = z.1 ↔ odd z.1 j = y.1 := by
    constructor <;> intro h <;> rw [← h,odd_twice]
  by_cases h : y=z
  · rw [h]
  by_cases ho : odd y.1 j = z.1
  · have hv := (congrArg vertical ho).symm.trans (vertical_odd _ _)
    simp [oddHop,hv,δ,ho,he.mp ho,h,Ne.symm h]
  simp [oddHop,δ,h,Ne.symm h,ho,mt he.mpr ho]

theorem even_symm (r : ℝ) (j : Fin n) (y z : Half n) :
    evenHop r j y z = evenHop r j z y := by
  have he : even y.1 j = z.1 ↔ even z.1 j = y.1 := by
    constructor <;> intro h <;> rw [← h,even_twice]
  by_cases h : y=z
  · rw [h]
  by_cases ho : even y.1 j = z.1
  · have hv := (congrArg horizontal ho).symm.trans (horizontal_even _ _)
    simp [evenHop,hv,δ,ho,he.mp ho,h,Ne.symm h]
  simp [evenHop,δ,h,Ne.symm h,ho,mt he.mpr ho]

theorem odd_sum (j : Fin n) (y : Half n) (f : Arrows n → ℝ) :
    ∑ z, oddHop j y z * f z.1 =
      if vertical y.1 j = 0 then f y.1 + f (odd y.1 j) else 0 := by
  by_cases h : vertical y.1 j = 0
  · let b : Half n := ⟨odd y.1 j,odd_balanced h y.2⟩
    have hb (z : Half n) : odd y.1 j = z.1 ↔ b=z := ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
    simp [oddHop,h,add_mul,sum_add_distrib,δ,hb,ite_mul,b]
  simp [oddHop,h]

theorem even_sum (r : ℝ) (j : Fin n) (y : Half n) (f : Arrows n → ℝ) :
    ∑ z, evenHop r j y z * f z.1 =
      if horizontal y.1 j = 0 then f y.1 + r * f (even y.1 j) else 0 := by
  by_cases h : horizontal y.1 j = 0
  · let b : Half n := ⟨even y.1 j,even_balanced h y.2⟩
    have hb (z : Half n) : even y.1 j = z.1 ↔ b=z := ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
    simp [evenHop,h,add_mul,sum_add_distrib,δ,hb,ite_mul,mul_ite,b]
  simp [evenHop,h]

variable (n : ℕ) [NeZero n]

def arrowChain (s : Bit) : Matrix (Half n) (Half n) ℝ := fun y z =>
  ∑ j, (2 * δ y z - 2 * oddHop j y z - 2 * evenHop (sign (cut s j)) j y z)

def shifts (s : Bit) : Spin n := fun j => seam (cut s j)
def colourChain (s : Bit) : Matrix (Spin n) (Spin n) ℝ := twisted (finRotate n) (shifts n s)

theorem arrow_symm (s : Bit) : (arrowChain n s)ᵀ = arrowChain n s := by
  ext y z
  simp only [arrowChain,transpose_apply,odd_symm _ z y,even_symm _ _ z y,δ_symm z y]

theorem colour_symm (s : Bit) : (colourChain n s)ᵀ = colourChain n s := by
  rw [colourChain,twisted_eq,edgeHamiltonian,transpose_sub,transpose_smul,transpose_one,edge_symm]

@[simp] theorem colour_zero : colourChain n 0 = Potts.H (C := Colour) (finRotate n) := by
  have h : shifts n 0 = 0 := by
    funext i
    simp [shifts,cut,show seam 0 = 0 by decide]
  rw [colourChain,h,twisted_zero]

theorem mass (s : Bit) : ∑ j, shifts n s j = seam s := by
  rw [sum_eq_single 0]
  · simp [shifts,cut]
  · intro j _ hj
    simp [shifts,cut,hj,show seam 0 = 0 by decide]
  simp

end Quench.Bethe.Four
end
