import Kpz.ThermalCorrected.FixedField

/-!
# Exceptional temperatures with a fixed field

The extra commutator in the end flux has zero expectation at zero
inverse temperature, even with a field, if that field commutes with
the first-site completion. The first-site variance then ensures that
a nonzero coefficient gives a nonzero analytic function.
-/

noncomputable section
namespace Kpz.ThermalTransport.FiniteRow

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian
open Kpz.Yangian.Corrected.Window SpinMoment Kpz.ThermalState.Block
open Matrix Finset Filter Topology
open scoped Kronecker Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n m r : ℕ} [NeZero d] {S : Cartesian (One d)} {η : Bond d}
  {γ : Type} [Fintype γ] [DecidableEq γ] {P : Pattern S γ} {f : Completion S} {κ : ℝ}

namespace Pattern.Neutral
variable {p : One d} (hp : P.Neutral p)

omit [DecidableEq γ] in
theorem overlap_zero (hη : Isotropic η S) (hf : Commute p f.first) (κ : ℝ) :
    hp.overlap f κ η 0 = κ*edgeResponse (fieldBond hp.minus) 1
      (fun n => loc (0:Fin (n+1)) (S 2)) (S 2) := by
  have ht : FirstSites (fun n => loc (0:Fin (n+1)) (S 2)) 0 := by
    simpa using (FirstSites.scaled (1:ℂ) (S 2))
  have h₀ : Isotropic (fieldBond hp.minus) S :=
    ⟨hη.herm,hη.vector,fun i => fieldBond_conserves hp.minus (hp.spin i).neg_left⟩
  refine Tendsto.limUnder_eq (((edgeResponse_limit (h₀.basis_zero 2 1) ht).const_mul κ).congr fun n => ?_)
  let H := (fieldBond hp.minus).HZ 0 (n+1)
  let X := loc (0:Fin (n+1)) f.first
  let Q := ∑ i : Fin (n+1), loc i (S 2)
  have hX : Commute H X := fieldBond_site hp.minus hf.neg_left _
  have hQ : Commute X Q := site_total (f.first_spin 2) _
  have hd (Y : Obs d (n+1)) : gibbs H 1 (spinDeriv X Y*Q) = 0 := by
    have hs : spinDeriv X Q = 0 := by rw [spinDeriv,hQ.eq,sub_self,smul_zero]
    have h := gibbs_spinDeriv H X (Y*Q) 1 hX
    rwa [spinDeriv_mul,hs,Matrix.mul_zero,add_zero] at h
  have hh : (hp.exponent η 0).HZ 0 (n+1) = H := by
    rw [exponent,affineBond_HZ,Complex.ofReal_zero,zero_smul,add_zero]
  change κ*(edgeProbe _ 1 _ _ n).re = (edgeProbe _ 1 _ _ n).re
  rw [edgeProbe,edgeProbe,hh,edgeMatrix_value,edgeMatrix_value,firstFlux,Matrix.sub_mul,
    gibbs_sub,hd,sub_zero,smul_mul_assoc,gibbs_smul,Complex.re_ofReal_mul]

omit [DecidableEq γ] in
theorem nonzero (hη : Isotropic η S) (hn : S 2 ≠ 0)
    (hf : Commute p f.first) (hκ : κ ≠ 0) : hp.overlap f κ η 0 ≠ 0 := by
  rw [hp.overlap_zero hη hf]
  exact mul_ne_zero hκ (field_edge_positive hp.minus (fun i => (hp.spin i).neg_left) hη hn).ne'

theorem exceptions (hη : Isotropic η S) (hB : P.Boundary η f κ m)
    (hw : ∀ c, (P.tagged κ).width c ≤ r) (hn : S 2 ≠ 0)
    (hf : Commute p f.first) (hκ : κ ≠ 0) {K : Set ℝ} (hK : IsCompact K) :
    {β ∈ K | hp.overlap f κ η β = 0}.Finite :=
  finite_zeros (hp.analytic hη hB hw) (hp.nonzero hη hn hf hκ) hK

end Pattern.Neutral
end Kpz.ThermalTransport.FiniteRow
