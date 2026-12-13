module

public import Quench.Three.Characters.Thermal
public import Quench.Three.Characters.VacuumCount
public import Quench.Three.Characters.ThetaAsymptotic

/-!
# The joint generating function on two independent upper half-planes

Normal convergence on bounded horizontal strips follows from the
positive heat trace. In particular the generating function is
holomorphic separately in the two variables.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Modular

open Complex
open scoped Real

variable {z t : ℂ} {A B : ℝ}

def mode (a : Label) (z t : ℂ) :=
  (count a : ℂ) * turn a.chiralL z * turn a.chiralR t

def series (z t : ℂ) := ∑' a, mode a z t

theorem Label.left_lower (a : Label) : -(1/30) ≤ a.chiralL :=
  a.lower_rho.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem Label.right_lower (a : Label) : -(1/30) ≤ a.chiralR :=
  a.lower_rho.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem mode_norm (a : Label) (z t : ℂ) :
    ‖mode a z t‖ = count a * Real.exp (-(2*π)*(a.chiralL*z.im+a.chiralR*t.im)) := by
  rw [mode,norm_mul,norm_mul,norm_natCast,turn_norm,turn_norm,mul_assoc,← Real.exp_add]
  ring_nf

theorem mode_bound (a : Label) (hA : 0 < A) (hz : z.im ∈ Set.Icc A B)
    (ht : t.im ∈ Set.Icc A B) :
    ‖mode a z t‖ ≤ count a * Real.exp (-A*a.rate) * Real.exp (2*π*B/15) := by
  rw [mode_norm,mul_assoc,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
  rw [a.energy]
  have h : -(B/15) ≤ a.chiralL*(z.im-A)+a.chiralR*(t.im-A) := by
    linarith [mul_le_mul_of_nonneg_right a.left_lower (sub_nonneg.mpr hz.1),
      mul_le_mul_of_nonneg_right a.right_lower (sub_nonneg.mpr ht.1),hz.2,ht.2]
  linarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]

theorem mode_summable (hz : 0 < z.im) (ht : 0 < t.im) :
    Summable (fun a => mode a z t) := by
  have h := lt_min hz ht
  exact ((count_summable h).mul_right (Real.exp (2*π*max z.im t.im/15))).of_norm_bounded
    (fun a => mode_bound a h ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩)

theorem series_diff (hz : 0 < z.im) (ht : 0 < t.im) :
    DifferentiableAt ℂ (fun u => series u t) z ∧ DifferentiableAt ℂ (series z) t := by
  let A := min z.im t.im / 2
  let B := max z.im t.im + 1
  have ha : 0 < A := half_pos (lt_min hz ht)
  let U := {u : ℂ | u.im ∈ Set.Ioo A B}
  have ho : IsOpen U := isOpen_Ioo.preimage continuous_im
  have h₁ : z.im ∈ Set.Ioo A B :=
    ⟨(half_lt_self (lt_min hz ht)).trans_le (min_le_left _ _),
      (le_max_left _ _).trans_lt (lt_add_one _)⟩
  have h₂ : t.im ∈ Set.Ioo A B :=
    ⟨(half_lt_self (lt_min hz ht)).trans_le (min_le_right _ _),
      (le_max_right _ _).trans_lt (lt_add_one _)⟩
  have hb := (count_summable ha).mul_right (Real.exp (2*π*B/15))
  constructor
  · exact (Complex.differentiableOn_tsum_of_summable_norm (F := fun a u => mode a u t)
      (U := U) hb (fun a => by unfold mode turn;fun_prop) ho
      (fun a _ hu => mode_bound a ha (Set.Ioo_subset_Icc_self hu) (Set.Ioo_subset_Icc_self h₂)))
      |>.differentiableAt (ho.mem_nhds h₁)
  exact (Complex.differentiableOn_tsum_of_summable_norm (F := fun a u => mode a z u)
    (U := U) hb (fun a => by unfold mode turn;fun_prop) ho
    (fun a _ hu => mode_bound a ha (Set.Ioo_subset_Icc_self h₁) (Set.Ioo_subset_Icc_self hu)))
    |>.differentiableAt (ho.mem_nhds h₂)

end Quench.Potts.Three.Modular
end
