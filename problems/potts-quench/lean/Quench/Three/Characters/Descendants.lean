module

public import Quench.Three.Characters.ThetaSlope

/-!
# First chiral descendants of the actual three-state levels

The vacuum family has no first descendant. In the energy family there
are two, while each charged family has one per charge. These integer
counts are extracted from the microscopic degeneracies.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Modular

open Complex FourPhase ModularForm

local notation "∞ᵢ" => (comap Complex.im (atTop : Filter ℝ))

theorem numerator_eq (i : Index) (z : ℂ) : normalized i z = numerator i z / euler z := by
  have h (m : ℕ) : strand m z / turn (rho i) z =
      shiftedTheta (rho i+1/24) m z / euler z := by
    rw [strand,eta_eq,shiftedTheta,turn_add,div_div,div_div]
    ring_nf
  fin_cases i <;> simp at h <;> simp [normalized,numerator,f,combine,add_div,sub_div,h]

theorem normalized_slope (i : Index) :
    Slope (normalized i) 1 (![-1,1,0,0] i + 1) := by
  have h := ((Tendsto.sub (numerator_slope i) euler_slope).div euler_limit one_ne_zero)
  rw [sub_neg_eq_add,div_one] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_comap : Tendsto Complex.im ∞ᵢ atTop).eventually
    (eventually_gt_atTop 0)] with z hz
  have he : euler z ≠ 0 := eta_tprod_ne_zero hz
  have ht : turn 1 z ≠ 0 := exp_ne_zero _
  rw [Pi.div_apply,numerator_eq]
  field_simp
  ring

theorem descendant_one (i : Index) : descendant i 1 = ![0,2,1,1] i := by
  have ht := (character_expansion i).tail.constant
  simp only [descendant_zero,Nat.cast_one,zero_add] at ht
  have hz : Tendsto axis atTop ∞ᵢ := by
    rw [tendsto_comap_iff,show im ∘ axis = id from funext axis_im]
    exact tendsto_id
  have he := tendsto_nhds_unique ht (Tendsto.comp (normalized_slope i) hz)
  fin_cases i <;> norm_num at he ⊢ <;> exact_mod_cast he

theorem missing_vacuum (n : ℕ) : coeff 0 1 n = 0 ∧ coeff 0 n 1 = 0 := by
  rw [multiplicity_formula 0 1 n,multiplicity_formula 0 n 1,descendant_one]
  simp

theorem stable_descendants (i : Index) (m n : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ S : RowSpectrum Colour N,
      multiplicity S ⟨i,m,n⟩ = (if first i then 2 else 1) * descendant i m * descendant i n := by
  rw [← primary_eq,← multiplicity_formula]
  exact count_eventually _

end Quench.Potts.Three.Modular
end
