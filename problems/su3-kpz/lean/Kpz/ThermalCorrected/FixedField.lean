import Kpz.ThermalCorrected.FieldBoundary
import Kpz.ThermalCorrected.FieldVariance

/-!
# The overlap as a function of temperature at fixed field

The Gibbs exponent varies affinely with inverse temperature when
the field is fixed. At nonzero inverse temperature one can include
the field in the energy instead. The two descriptions give exactly
the same overlap, and the former is regular through zero.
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

omit [NeZero d] [Fintype γ] [DecidableEq γ] in
include hp in
theorem minus : (-p)ᴴ = -p := by rw [conjTranspose_neg,hp.real]

def energy (η : Bond d) (β : ℝ) := affineBond η (fieldBond hp.real) (-β⁻¹)

def exponent (η : Bond d) (β : ℝ) := affineBond (fieldBond hp.minus) η β

omit [Fintype γ] [DecidableEq γ] in
theorem exponent_isotropic (hη : Isotropic η S) (β : ℝ) :
    Isotropic (hp.exponent η β) S :=
  affineBond_isotropic ⟨hη.herm,hη.vector,fun i => fieldBond_conserves hp.minus
    (hp.spin i).neg_left⟩ hη.conserves β

omit [Fintype γ] [DecidableEq γ] in
theorem exponent_open (η : Bond d) (β : ℝ) (n : ℕ) :
    (hp.exponent η β).HZ 0 (n+1) = fieldEnergy η β p n + loc (Fin.last n) p := by
  rw [exponent,affineBond_HZ,fieldBond_HZ,fieldEnergy,Fin.sum_univ_castSucc,Complex.coe_smul]
  simp only [loc_neg,sum_neg_distrib]
  abel

omit [Fintype γ] [DecidableEq γ] in
theorem exponent_eq (η : Bond d) {β : ℝ} (hb : β ≠ 0) (n : ℕ) :
    (hp.exponent η β).HZ 0 (n+1) = β • (hp.energy η β).HZ 0 (n+1) := by
  rw [exponent,energy,affineBond_HZ,affineBond_HZ,fieldBond_HZ,fieldBond_HZ,
    Complex.coe_smul,Complex.coe_smul,smul_add,smul_smul,mul_neg,mul_inv_cancel₀ hb]
  simp [loc_neg,add_comm]

def overlap (f : Completion S) (κ : ℝ) (η : Bond d) (β : ℝ) :=
  edgeResponse (hp.exponent η β) 1 ((P.tagged κ).firstFlux κ f) (S 2)

omit [DecidableEq γ] in
theorem overlap_eq (f : Completion S) (κ : ℝ) (η : Bond d) {β : ℝ} (hb : β ≠ 0) :
    hp.overlap f κ η β = P.coupling (hp.complete f (-β⁻¹)) κ (hp.energy η β) β := by
  simp only [overlap,coupling,edgeResponse,edgeProbe,hp.exponent_eq η hb,gibbs_scale]
  rfl

theorem analytic (hη : Isotropic η S) (hB : P.Boundary η f κ m)
    (hw : ∀ c, (P.tagged κ).width c ≤ r) :
    AnalyticOnNhd ℝ (hp.overlap f κ η) Set.univ :=
  edgeResponse_analytic (fieldBond hp.minus) η (hB.flux hη hw).first.toFirstSites
    (fun x => (hp.exponent_isotropic hη x).basis_zero 2 1)

end Pattern.Neutral
end Kpz.ThermalTransport.FiniteRow
