import Kpz.ThermalCorrected.PatternResponse

/-!
# Susceptibility at the free end

When the bonds include the complete energy at the first site, the
response of that site to a uniform field gives the current overlap.
The last site may still need a separate energy term.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalTransport.FiniteRow
attribute [local instance 100] LieRing.ofAssociativeRing
open Filter Topology

variable {d m r : ℕ} [NeZero d] {S : Cartesian (One d)} {η : Bond d} {κ : ℝ}
  {γ : Type} [Fintype γ] [DecidableEq γ] {P : Pattern S γ} {f : Completion S}

theorem Pattern.Boundary.end_susceptibility (hη : Isotropic η S) (hB : P.Boundary η f κ m)
    (hw : ∀ c, (P.tagged κ).width c ≤ r) (hf : f.first = 0) (β : ℝ) :
    Tendsto (fun n => κ*(gibbs (η.HZ 0 (n+1)) β
      (loc 0 (S 2)*∑ i : Fin (n+1), loc i (S 2))).re) atTop (𝓝 (P.coupling f κ η β)) := by
  have he := hB.flux hη hw
  refine (edgeResponse_limit (hη.basis_zero 2 β) he.first.toFirstSites).congr fun n => ?_
  have hW : (P.tagged κ).firstFlux κ f n = (κ:ℂ)•loc (0 : Fin (n+1)) (S 2) := by
    rw [Pattern.firstFlux,hf,loc_zero,spinDeriv,Matrix.zero_mul,Matrix.mul_zero,sub_zero,smul_zero,sub_zero]
  rw [edgeProbe,edgeMatrix_value,hW,smul_mul_assoc,gibbs_smul,Complex.re_ofReal_mul]

theorem Pattern.Boundary.coupling_eq (hη : Isotropic η S) (hB : P.Boundary η f κ m)
    (hw : ∀ c, (P.tagged κ).width c ≤ r) (hf : f.first = 0) (β : ℝ) :
    P.coupling f κ η β = κ*edgeResponse η β (fun n => loc (0:Fin (n+1)) (S 2)) (S 2) := by
  have ht : FirstSites (fun n => loc (0:Fin (n+1)) (S 2)) 0 := by
    simpa using (FirstSites.scaled (1:ℂ) (S 2))
  have h := (edgeResponse_limit (hη.basis_zero 2 β) ht).const_mul κ
  apply tendsto_nhds_unique (hB.end_susceptibility hη hw hf β)
  exact h.congr fun n => by rw [edgeProbe,edgeMatrix_value]

end Kpz.ThermalTransport.FiniteRow
