module

public import Squeezing.HomogeneousArithmetic
public import Squeezing.GraphEnergyTorusPower
public import Squeezing.GraphEnergyThermalGraph

@[expose] public section

/-!
# Analytic families that include a complete exchange graph
-/

noncomputable section
namespace Squeezing.Homogeneous
open Filter ChainOperators
open scoped Topology InnerProductSpace

open GraphEnergy GraphDynamics GraphSpin SpinTraces OAT HybridCasimir GuardHilbert

variable {N : ℕ} {J Jz : ℝ}

def bonds (x z : Mat N) : Op N :=
  -(((1/2:ℝ):ℂ) • V x x z)

theorem bonds_eq (P : Mat N) (J Jz : ℝ) : xxz 0 J Jz P = bonds (J • P) (Jz • P) := by
  rw [xxz,bonds,zero_sub]

theorem bonds_physical (x z : Mat N) : SpinHamiltonian (bonds x z) := by
  constructor
  · apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    have hh : star (V x x z) = V x x z :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (V_symmetric _ _ _)
    change star (bonds x z) = _
    rw [bonds,star_neg (((1/2:ℝ):ℂ) • V x x z),star_smul ((1/2:ℝ):ℂ) (V x x z),Complex.star_def,Complex.conj_ofReal,hh]
  · exact (HybridQuench.commute_scalar (V_charge x z) ((1/2:ℝ):ℂ)).neg_left

def allPairs (N : ℕ) : Mat N := Matrix.of (fun _ _ => 1)

theorem component_all (A : Single) (N : ℕ) :
    component A (allPairs N) = (halfSpin N A)^2 := by
  have hs : halfSpin N A = ∑ i : Fin N, site A i := by
    rw [halfSpin,CollectiveTraces.sumLocal,Finset.smul_sum]
    rfl
  rw [hs,sq,Finset.sum_mul]
  simp only [component,allPairs,Matrix.of_apply,Complex.ofReal_one,one_smul,Finset.mul_sum]

theorem component_identity {A : Single} (h : Axis A) (N : ℕ) :
    component A (1 : Mat N) = ((N:ℂ)/4) • (1:Op N) := by
  have hr (i : Fin N) : (∑ j, (((1:Mat N) i j):ℂ) • (site A i * site A j)) =
      (1/4:ℂ) • (1:Op N) := by
    rw [Finset.sum_eq_single i]
    · rw [Matrix.one_apply_eq,Complex.ofReal_one,one_smul,h.site_square]
    · intro j _ hj
      rw [Matrix.one_apply_ne hj.symm,Complex.ofReal_zero]
      module
    simp
  rw [component]
  simp only [hr,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  congr 1
  ring

def complete (N : ℕ) (J Jz : ℝ) :=
  bonds (J • allPairs N) (Jz • allPairs N)

theorem complete_eq (N : ℕ) (J Jz : ℝ) :
    complete N J Jz =
      (((J-Jz)/2:ℝ):ℂ) • (jz N)^2 - ((J/2:ℝ):ℂ) • casimir N := by
  rw [complete,bonds,V,component_scale,component_scale,component_scale,casimir,x_halfSpin,
    y_halfSpin,z_halfSpin,component_all,component_all,component_all]
  push_cast
  module

theorem complete_twists (N : ℕ) (hs : Separates J Jz) : Twists (complete N J Jz) := by
  obtain ⟨s⟩ := QuarticThermal.levels (Rotational.total_spin N)
    (Rotational.total_spin N) (Commute.refl _)
  have h : Joint (complete N J Jz) s.B
      (fun i => ((J-Jz)*s.m i^2-J*s.E i)/2+0) s.m := by
    refine ⟨fun i => ?_,s.hm⟩
    rw [complete_eq,sub_apply,smul_apply,smul_apply,sq,mul_apply_eq_comp,
      s.hm,map_smul,s.hm,s.hE]
    push_cast
    module
  exact h.twists (hs.spans (quarter_spin s) (quarter_charge h) N 0)

theorem affine_diagonal (x z : Mat N) (u v : ℝ) :
    AffineImage (bonds x z) (bonds (x+u • (1:Mat N)) (z+v • (1:Mat N))) := by
  refine ⟨1,-((N:ℝ)/8*(2*u+v)), ?_⟩
  rw [bonds,bonds,V_add]
  simp only [V,component_scale,
    component_identity x_axis,component_identity y_axis,component_identity z_axis]
  push_cast
  module

end Squeezing.Homogeneous
