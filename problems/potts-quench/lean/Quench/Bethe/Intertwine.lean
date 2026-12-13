module

public import Quench.Bethe.Chain

/-!
# The four-colour chain and the two twists of the isotropic spin chain
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe.Four

open Matrix Potts FK.Network.Fourier
open scoped Classical

variable {n : ℕ}

variable [NeZero n]

theorem transverse (d : Bit) (j : Fin n) (y : Half n) (x : Spin n) :
    2 * ∑ z, oddHop j y z * transform d z x =
      ∑ a, recolour j x a * transform d y a := by
  simp only [transform]
  rw [odd_sum j _ (fun z => overlap d z x),on_site]
  split_ifs <;> ring

theorem exchange (s d : Bit) (j : Fin n) (y : Half n) (x : Spin n) :
    2 * ∑ z, evenHop (sign (cut s j)) j y z * transform d z x =
      q Colour * δ (x j + shifts n (s+d) j) (x (prev j)) * transform d y x := by
  simp only [transform,shifts]
  rw [even_sum _ j _ (fun z => overlap d z x),on_bond]
  split_ifs <;> ring

theorem change_basis (s d : Bit) :
    arrowChain n s * transform d = transform d * colourChain n (s+d) := by
  ext y x
  rw [Matrix.mul_apply,Matrix.mul_apply]
  have ht (a : Spin n) : colourChain n (s+d) a x = colourChain n (s+d) x a :=
    congrFun (congrFun (colour_symm n (s+d)) x) a
  simp only [ht]
  simp only [arrowChain,colourChain,twisted,sum_mul,mul_sum]
  rw [sum_comm,sum_comm (s := (univ : Finset (Spin n)))]
  refine sum_congr rfl fun j _ => ?_
  conv_lhs => simp only [sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]
  have hy : ∑ z : Half n, δ y z * transform d z x = transform d y x := by
    simp [δ,ite_mul]
  have hx : ∑ a : Spin n, transform d y a *
      ((2-q Colour * δ (a j+shifts n (s+d) j) (a (prev j))) * δ x a - recolour j x a) =
      (2 - q Colour * δ (x j+shifts n (s+d) j) (x (prev j))) * transform d y x -
       ∑ a, recolour j x a * transform d y a := by
    simp only [mul_sub,sum_sub_distrib,← mul_assoc]
    congr 1
    · simp [δ,mul_ite,mul_comm]
      split_ifs <;> ring
    exact sum_congr rfl fun i _ => mul_comm _ _
  unfold prev at hx
  rw [hy,transverse,exchange,hx]
  unfold prev
  ring

theorem change_back (s d : Bit) :
    (transform d)ᵀ * arrowChain n s = colourChain n (s+d) * (transform d)ᵀ := by
  have h := congrArg transpose (change_basis (n := n) s d)
  rwa [transpose_mul,transpose_mul,arrow_symm,colour_symm] at h

theorem from_colour {s : Bit} {v : Spin n → ℝ} {e : ℝ}
    (h : colourChain n s *ᵥ v = e • v) :
    arrowChain n s *ᵥ (transform 0 *ᵥ v) = e • (transform 0 *ᵥ v) := by
  rw [mulVec_mulVec,change_basis,add_zero,← mulVec_mulVec,h,mulVec_smul]

theorem from_arrow {s : Bit} {w : Half n → ℝ} {e : ℝ}
    (h : arrowChain n s *ᵥ w = e • w) (d : Bit) :
    colourChain n (s+d) *ᵥ ((transform d)ᵀ *ᵥ w) = e • ((transform d)ᵀ *ᵥ w) := by
  rw [mulVec_mulVec,← change_back,← mulVec_mulVec,h,mulVec_smul]

end Quench.Bethe.Four
end
