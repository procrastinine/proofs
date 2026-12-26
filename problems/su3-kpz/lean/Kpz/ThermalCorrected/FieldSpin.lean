import Kpz.ThermalCorrected.IsotropicPowers
import Kpz.ThermalCorrected.FieldCorrelation
import Kpz.ThermalCorrected.FixedField

/-!
# Spin symmetry at fixed field

Every spin component has mean zero in the state with field.
Consequently the comparison between the two open chains gives
the equality of their normalized current and spin spectra.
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
theorem comm_component (v : Fin 3 → ℝ) : Commute p (component S v) :=
  Commute.sum_right _ _ _ fun a _ => (hp.spin a).smul_right _

omit [Fintype γ] [DecidableEq γ] in
include hp in
theorem field_total (hη : Isotropic η S) (β : ℝ) (n : ℕ) (a : Fin 3) :
    Commute (fieldEnergy η β p n) (∑ i : Fin (n+1), loc i (S a)) := by
  rw [fieldEnergy]
  exact ((η.HZ_comm_total (hη.conserves a) 0 _).smul_left _).sub_left
    (Commute.sum_left _ _ _ fun i _ => site_total (hp.spin a) i)

omit [Fintype γ] [DecidableEq γ] in
include hp in
theorem field_basis_zero (hη : Isotropic η S) (β : ℝ) (n : ℕ) (j : Fin (n+1)) :
    ∀ a, gibbs (fieldEnergy η β p n) 1 (loc j (S a)) = 0 := by
  have hc := hp.field_total hη β n
  have hd (a b c : Fin 3) (h : adM (S a) (S b) = Complex.I • S c) :
      gibbs (fieldEnergy η β p n) 1 (loc j (S c)) = 0 := by
    have hs : gibbs (fieldEnergy η β p n) 1 (adM (∑ i : Fin (n+1), loc i (S a)) (loc j (S b))) = 0 := by
      rw [ad_apply,gibbs_sub,gibbs_cycle _ _ _ _ (hc a),sub_self]
    rw [total_ad,h,loc_smul,gibbs_smul] at hs
    exact (mul_eq_zero.mp hs).resolve_left Complex.I_ne_zero
  intro a
  fin_cases a
  · exact hd 1 2 0 hη.vector.yz
  · exact hd 2 0 1 hη.vector.zx
  · exact hd 0 1 2 hη.vector.xy

omit [Fintype γ] [DecidableEq γ] in
include hp in
theorem field_zero (hη : Isotropic η S) (β : ℝ) (n : ℕ) (j : Fin (n+1)) (v : Fin 3 → ℝ) :
    gibbs (fieldEnergy η β p n) 1 (loc j (component S v)) = 0 := by
  have hz := hp.field_basis_zero hη β n j
  rw [component,loc_sum,gibbs_sum]
  exact sum_eq_zero fun i _ => by rw [loc_smul,gibbs_smul,hz,mul_zero]

omit [Fintype γ] [DecidableEq γ] in
theorem correlation (hη : Isotropic η S) (hc : η.Conserves p) {β : ℝ} (hb : β ≠ 0)
    {v : Fin 3 → ℝ} (hv : component S v ≠ 0) :
    (polarCharge η β hc hp.real (component S v) (hη.component_conserved v)
      (hη.component_trace v) hv).correlation =
    (thermalCharge (hp.energy η β) β (component S v) ((hp.isotropic hη _).component_conserved v)
      (hη.component_trace v) hv).correlation :=
  field_correlation hp.real hc (hp.comm_component v) hb (hη.component_conserved v)
    (hη.component_herm v) (hη.component_trace v) hv (fun _ => hp.field_zero hη β _ _ v)
    ((hp.isotropic hη _).component_zero v β)

omit [Fintype γ] [DecidableEq γ] in
theorem field_spectrum (hη : Isotropic η S) (hc : η.Conserves p) (β : ℝ)
    {v : Fin 3 → ℝ} (hv : component S v ≠ 0) :
    (polarCharge η β hc hp.real (component S v) (hη.component_conserved v)
      (hη.component_trace v) hv).spectrum.symm =
    (polarCharge η β hc hp.real (S 2) (hη.conserves 2)
      (hη.basis_trace 2) (hη.basis_nonzero hv)).spectrum.symm := by
  let G := GibbsLimit.polar η β hc hp.real
  refine spectrum_of_multiple _ _ (Isotropic.length_pos hv).ne' fun t x => ?_
  have h₁ := G.polarSpin_limit _ (hη.component_conserved v)
    (G.susceptibility_positive _ (hη.component_trace v) hv)
    (hη.component_herm v) (fun _ => hp.field_zero hη β _ _ v) t x
  have h₂ := G.polarSpin_limit _ (hη.conserves 2)
    (G.susceptibility_positive _ (hη.basis_trace 2) (hη.basis_nonzero hv))
    (hη.herm 2) (fun _ => hp.field_basis_zero hη β _ _ 2) t x
  refine tendsto_nhds_unique h₁ ((h₂.const_mul (lengthSq v)).congr' ?_)
  filter_upwards [eventually_ge_atTop x.natAbs] with n hn
  exact hη.in_box_direction (hp.field_total hη β (edges n)) 1 t x hn v

end Pattern.Neutral
end Kpz.ThermalTransport.FiniteRow
