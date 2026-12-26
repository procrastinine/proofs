import Kpz.Hubbard.ChemicalField
import Kpz.Hubbard.BulkOverlap
import Kpz.ThermalCorrected.ProductField

/-!
# The Hubbard overlap with a fixed chemical field

We keep the physical Hamiltonian independent of the field. For
nonzero β the same spin overlap can be computed by using the chemical
potential z/β in the energy. At β equal to zero the expectation
reduces to the weights of the four local occupation states.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian Kpz.Yangian.Corrected
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.Hubbard

variable (U z β : ℝ)

/-- Current overlap for a spin charge with current coefficient one. -/
def spinResponse (U z β : ℝ) :=
  U * (neutral_spin U z).overlap (ends U 0) (2/U) (hubbard U 0) β

theorem spinResponse_eq (hb : β ≠ 0) :
    spinResponse U z β = U * spinOverlap U (z/β) β := by
  rw [spinResponse,Pattern.Neutral.overlap_eq _ _ _ _ hb,chemical_energy]
  rfl

theorem chemical_weight : ThermalState.weight (-chemical z) 1 =
    diagonal fun p : Fin 4 => (Real.exp (siteEnergy 0 (-z) p) : ℂ) := by
  have he : chemical z = onsite 0 (-z) := by simp [chemical,onsite]
  rw [ThermalState.weight,neg_neg,one_smul,he,onsite_diagonal,Matrix.exp_diagonal,Pi.exp_def]
  congr 1
  funext p
  rw [← Complex.exp_eq_exp_ℂ,Complex.ofReal_exp]

theorem chemical_variance :
    (gibbs (-chemical z) 1 (spin 2 * spin 2)).re = Real.exp z / (2*(1+Real.exp z)^2) := by
  let W := ThermalState.weight (-chemical z) 1
  have h₁ : trace W = ((Real.exp (-z) + 2 + Real.exp z : ℝ):ℂ) := by
    rw [show W = _ from chemical_weight z,trace_diagonal,Fin.sum_univ_four]
    simp [siteEnergy]
    ring
  have h₂ : trace (W*(spin 2*spin 2)) = ((1/2:ℝ):ℂ) := by
    rw [show W = _ from chemical_weight z,spin_diagonal,diagonal_mul_diagonal,
      diagonal_mul_diagonal,trace_diagonal,Fin.sum_univ_four]
    norm_num [siteEnergy,twiceSpin]
  change (trace (W*(spin 2*spin 2))/trace W).re = _
  rw [h₁,h₂,← Complex.ofReal_div,Complex.ofReal_re,Real.exp_neg]
  have hz := Real.exp_pos z
  field_simp
  ring

theorem spinResponse_zero (hU : U ≠ 0) :
    spinResponse U z 0 = Real.exp z / (1+Real.exp z)^2 := by
  have hf : Commute (chemical z) (ends U 0).first := Commute.zero_right _
  have h := (neutral_spin U z).overlap_zero (f:=ends U 0) (hubbard_isotropic U 0) hf (2/U)
  have he := product_edge (neutral_spin U z).minus (S:=spin)
    (fun a => (chemical_spin z a).neg_left) (hubbard_isotropic U 0)
  rw [spinResponse,h,he,chemical_variance]
  have hz := Real.exp_pos z
  field_simp

theorem spinResponse_bulk (hU : U ≠ 0) (hb : β ≠ 0) :
    spinResponse U z β =
      (-(bulkValue (hubbard U (z/β)) β kinetic).re / 4 -
        2*U*∑' j : ℕ, ((j+1:ℕ):ℝ) * spinCorrelation (hubbard U (z/β)) (spin 2) β (j+1:ℕ)) / β := by
  rw [spinResponse_eq U z β hb]
  exact spin_bulk_formula _ _ _ hU hb

theorem spinResponse_bound (hU : U ≠ 0) :
    Real.exp (-(2*|β|))/(2*(1+Real.exp (-(β*U/2))*Real.cosh z)) ≤ spinResponse U z β := by
  by_cases hb : β = 0
  · subst β
    rw [spinResponse_zero U z hU,Real.cosh_eq]
    simp only [abs_zero,mul_zero,neg_zero,Real.exp_zero,zero_mul,zero_div,one_mul,Real.exp_neg]
    have hz := Real.exp_pos z
    apply le_of_eq
    field_simp
    ring
  rw [spinResponse_eq U z β hb]
  have h := overlap_bound U (z/β) β hU
  rw [firstBound,mul_div_cancel₀ _ hb] at h
  have ht := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)
  have p := Real.cosh_pos z
  convert ht using 1
  · field_simp
    ring
  · ring

theorem spinResponse_pos (hU : U ≠ 0) : 0 < spinResponse U z β := by
  have := Real.cosh_pos z
  exact lt_of_lt_of_le (by positivity) (spinResponse_bound U z β hU)

theorem spinResponse_analytic : AnalyticOnNhd ℝ (spinResponse U z) Set.univ := by
  by_cases hU : U = 0
  · subst U
    unfold spinResponse
    simp only [zero_mul]
    exact analyticOnNhd_const
  exact analyticOnNhd_const.mul ((neutral_spin U z).analytic (hubbard_isotropic U 0)
    (spin_boundary U 0 hU) (r:=2)
    (fun c => match c with | none => Nat.le_succ 1 | some _ => le_rfl))

theorem spinResponse_limit (hU : U ≠ 0) :
    Tendsto (fun i => (U:ℂ) * gibbs (fieldEnergy (hubbard U 0) β (chemical z) (2*i)) 1
      (ThermalState.current ((hubbard U 0).HZ 0 (2*i+1)) (Yangian.left (centralCut i) (spin 2)) *
        (spinPattern U).charge (2*i+1))) atTop (𝓝 (spinResponse U z β:ℂ)) := by
  rw [spinResponse,Complex.ofReal_mul]
  exact ((neutral_spin U z).overlap_limit (hubbard_isotropic U 0) (chemical_conserved U 0 z)
    (spin_boundary U 0 hU) (r:=2)
    (fun c => match c with | none => Nat.le_succ 1 | some _ => le_rfl) β).const_mul _


end Kpz.Hubbard
