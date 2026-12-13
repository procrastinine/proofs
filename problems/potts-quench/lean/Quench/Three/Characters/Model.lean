module

public import Quench.Three.Characters.Factors

/-!
# The modular inversion matrix for the three-state offsets

The two small factors give a scalar model for the four-phase
algebra. Thus the inversion matrix is forced on the full space
of each modular action with this phase restriction.
-/

@[expose] public section
noncomputable section

open Finset Complex
namespace Quench.Potts.Three.Modular

open FourPhase

variable {A : Type*} [Ring A] [Algebra ℂ A]

def entry (i j : Index) :=
  scale * colour (first i) (first j) * golden (second i) (second j)

theorem entry_ne (i j : Index) : entry i j ≠ 0 :=
  mul_ne_zero (mul_ne_zero scale_ne (colour_ne _ _)) (golden_ne _ _)

theorem entry_star (i j : Index) : star (entry i j) = entry i j := by
  have hc (i j : Bool) : star (colour i j) = colour i j := by
    cases i <;> cases j <;> simp [colour]
  have hg (i j : Bool) : star (golden i j) = golden i j := by
    cases i <;> cases j <;> simp [golden,gold]
  have ha : star scale = scale := by
    simp only [scale,sinFive,star_div₀,star_mul',star_ofNat,star_def,conj_ofReal]
  simp only [entry,star_mul',hc,hg,ha]

def part (f : Bool → Bool → ℂ) (z : ℂ) (i j : Bool) :=
  f i false * f false j + z*(f i true*f true j)

theorem weighted_product (i j : Index) (u w v : ℂ) :
    ∑ k, (u*switch w (first k)*switch v (second k)) * (entry i k * entry k j) =
      u * scale^2 * part colour w (first i) (first j) * part golden v (second i) (second j) := by
  let F := fun b => switch w b * (colour (first i) b*colour b (first j))
  let G := fun b => switch v b * (golden (second i) b*golden b (second j))
  calc
    _ = u * scale^2 * ∑ k, F (first k)*G (second k) := by
      rw [mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold F G entry
      ring
    _ = _ := by
      rw [sum_pair]
      simp [F,G,part,switch,mul_assoc]

theorem square (i j : Index) :
    ∑ k, entry i k * entry k j = if i=j then 1 else 0 := by
  have hs (b : Bool) : switch 1 b = 1 := by simp [switch]
  have he := weighted_product i j 1 1 1
  simp only [hs,one_mul,mul_one,part,colour_sq,golden_sq] at he
  rw [he]
  by_cases h₁ : first i = first j
  · by_cases h₂ : second i = second j
    · rw [ite_eq_left h₁,ite_eq_left h₂,ite_eq_left (bit_injective i j h₁ h₂),mul_assoc,scale_sq]
    rw [ite_eq_right h₂,mul_zero,ite_eq_right (fun h => h₂ (congrArg second h))]
  rw [ite_eq_right h₁,mul_zero,zero_mul,ite_eq_right (fun h => h₁ (congrArg first h))]

theorem forward (i j : Index) :
    ∑ k, phases.z k * (entry i k * entry k j) =
      (phases.z i)⁻¹ * (phases.z j)⁻¹ * entry i j := by
  have he := weighted_product i j (phase (-1)) rootThree rootFive
  simp only [← factor_phase] at he
  rw [he,← mul_inv]
  apply mul_left_cancel₀ (mul_ne_zero (phases.ne i) (phases.ne j))
  rw [mul_inv_cancel_left₀ (mul_ne_zero (phases.ne i) (phases.ne j))]
  rw [factor_phase,factor_phase]
  calc
    _ = scale * (scale * phase (-1)^3) *
          (switch rootThree (first i)*switch rootThree (first j)*
            part colour rootThree (first i) (first j)) *
          (switch rootFive (second i)*switch rootFive (second j)*
            part golden rootFive (second i) (second j)) := by ring
    _ = _ := by
      rw [part,part,colour_forward,golden_forward,entry]
      linear_combination scale*colour (first i) (first j)*golden (second i) (second j)*scale_phase

theorem backward (i j : Index) :
    ∑ k, (phases.z k)⁻¹ * (entry i k * entry k j) =
      phases.z i * phases.z j * entry i j := by
  have hs (k : Index) : star (phases.z k) = (phases.z k)⁻¹ := phase_star _
  simpa only [star_sum,star_mul',entry_star,star_inv₀,hs,inv_inv] using congrArg star (forward i j)

def model : Model phases where
  P _ := 1
  B := entry
  idem _ := one_mul _
  left _ _ := one_mul _
  right _ _ := mul_one _
  square := square
  forward := forward
  backward := backward
  unit _ := rfl
  nonzero := entry_ne

theorem matrix_algebra [Nontrivial A] {S T : A} (h : Relations phases S T)
    (hg : Algebra.adjoin ℂ ({S,T} : Set A) = ⊤) :
    ∃ e : Matrix Index Index ℂ ≃ₐ[ℂ] A,
      e (Matrix.of entry) = S ∧ e (Matrix.diagonal phases.z) = T :=
  h.full_matrix model hg

end Quench.Potts.Three.Modular
end
