import Kpz.Ballistic.Criterion
import Kpz.Ballistic.EndDerivative
import Kpz.Ballistic.Variation

/-!
# The end state in a field

The exponent is β times the coupled Hamiltonian minus the field on
the register and on all spins. Varying the two fields together
differentiates this expectation in the direction of the full charge.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.ThermalDefect Kpz.Yangian
variable {η : Bond d} {β : ℝ} {ψ q : One d} {X E : Term α d} {b : Bool}
variable {R : Gate α d} {Q P : Matrix α α ℂ}
open Kpz.ThermalHierarchy

def attachment (β : ℝ) (P : Matrix α α ℂ) (ψ : One d) (C : Term α d) :=
  adjusted ψ ((β:ℂ) • C - auxHom α _ P)

def measured (η : Bond d) (β : ℝ) (P : Matrix α α ℂ) (ψ : One d)
    (C E : Term α d) (Q : Matrix α α ℂ) (q : One d) (n : ℕ) (v : ℝ) :=
  gibbs (endWeight η β (ψ + (v:ℂ) • q)
    ((β:ℂ) • C - auxHom α _ (P + (v:ℂ) • Q)) false n) 1 (thA 0 E)

def endMean (η : Bond d) (β : ℝ) (P : Matrix α α ℂ) (ψ : One d)
    (C E : Term α d) (Q : Matrix α α ℂ) (q : One d) (v : ℝ) :=
  limUnder atTop (fun n => measured η β P ψ C E Q q n v)

omit [Nonempty α] in
lemma attached_eq (η : Bond d) (β : ℝ) (P : Matrix α α ℂ) (hψ : ψᴴ = ψ)
    (C : Term α d) (n : ℕ) :
    Boundary.exponent (fieldAt η β hψ false) (attachment β P ψ C) n =
      endWeight η β ψ ((β:ℂ) • C - auxHom α _ P) false n := by
  rw [weight_eq η β hψ]
  rfl

omit [Nonempty α] in
lemma measured_eq (η : Bond d) (β : ℝ) (P : Matrix α α ℂ) (hψ : ψᴴ = ψ)
    (C E : Term α d) (Q : Matrix α α ℂ) (q : One d) (n : ℕ) (v : ℝ) :
    measured η β P ψ C E Q q n v =
      Boundary.sample (fieldAt η β hψ false) (attachment β P ψ C) E Q q n v := by
  rw [measured,Boundary.sample,Tilt.mean,attached_eq]
  refine congrArg (fun H : Joint α d (n+1) => gibbs H 1 (thA 0 E)) ?_
  rw [tilt,one_smul,neg_smul,← Complex.coe_smul,fullCharge,chargeOn,smul_add,
    endWeight,endWeight,fieldEnergy,fieldEnergy]
  simp only [Lax.loc_add,Lax.loc_smul,sum_add_distrib,← Finset.smul_sum,
    map_sub,map_smul,map_add,thA_aux]
  abel

omit [Nonempty α] in
lemma endMean_eq (η : Bond d) (β : ℝ) (P : Matrix α α ℂ) (hψ : ψᴴ = ψ)
    (C E : Term α d) (Q : Matrix α α ℂ) (q : One d) :
    endMean η β P ψ C E Q q =
      Boundary.expectation (fieldAt η β hψ false) (attachment β P ψ C) E Q q := by
  funext v
  simp only [endMean,Boundary.expectation,measured_eq η β P hψ]

namespace Jet
variable (J : Jet η R)

omit [Nonempty α] in
lemma compatible (hp : J.Symmetry P ψ) (hq : J.Symmetry Q q)
    (hpq : Commute P Q) (hc : Commute ψ q) (β : ℝ) :
    Boundary.Conserved (fieldAt η β hp.physical.herm false)
      (attachment β P ψ (J.C false)) Q q := by
  refine ⟨?_,hq.aux,hq.physical.herm,fun n => ?_⟩
  · change (adjusted ψ (J.field β P false))ᴴ = _
    rw [adjusted,conjTranspose_sub,conjTranspose_siteHom,J.field_herm hp.aux,hp.physical.herm]
    rfl
  · rw [attached_eq]
    change Commute (J.state β P ψ false n) _
    rw [J.state_eq]
    exact ((J.conserve hq _ _).smul_left _).sub_left (charge_charge hpq hc _)

lemma end_limit (hp : J.Symmetry P ψ) (hq : J.Symmetry Q q)
    (hpq : Commute P Q) (hc : Commute ψ q) (β : ℝ) {v : ℝ} (hv : |v| ≤ 2) :
    Tendsto (fun n => measured η β P ψ (J.C false) (J.E false) Q q n v) atTop
      (𝓝 (endMean η β P ψ (J.C false) (J.E false) Q q v)) := by
  simp only [measured_eq η β P hp.physical.herm,endMean_eq η β P hp.physical.herm]
  exact (J.compatible hp hq hpq hc β).mean_limit _ _ hv

lemma response_converges (hp : J.Symmetry P ψ) (hq : J.Symmetry Q q)
    (hpq : Commute P Q) (hc : Commute ψ q) (β : ℝ) :
    Tendsto (J.response β P ψ Q q) atTop
      (𝓝 (deriv (endMean η β P ψ (J.C false) (J.E false) Q q) 0)) := by
  have h := J.compatible hp hq hpq hc β
  rw [endMean_eq η β P hp.physical.herm,(h.hasDerivAt _).deriv]
  refine (h.response_limit _).congr (fun n => ?_)
  rw [Boundary.derivative_zero,attached_eq]
  rfl

theorem ballistic (hp : J.Symmetry P ψ) (hq : J.Symmetry Q q)
    (hpq : Commute P Q) (hc : Commute ψ q) (hs : J.Sufficient ψ Q)
    (G : GibbsLimit η β ψ) (hχ : 0 < G.susceptibility q)
    (hne : deriv (endMean η β P ψ (J.C false) (J.E false) Q q) 0 ≠ 0) :
    0 < ((G.charge q hq.physical.conserved hχ).spectrum.symm.I 0).real {0} := by
  have hv : Tendsto volume atTop atTop :=
    tendsto_atTop_mono (fun r : ℕ => show r ≤ volume r by unfold volume edges radius; omega)
      tendsto_id
  exact J.positive_atom hp hq hs G hχ fun h =>
    hne (tendsto_nhds_unique ((J.response_converges hp hq hpq hc β).comp hv) h)

end Jet

end Kpz.Ballistic
