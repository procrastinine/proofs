import Kpz.Hubbard.ChargeOverlap
import Kpz.ThermalCorrected.FieldTransport
import Kpz.ThermalOrder.FieldLaws

/-!
# Spin and charge transport on the two Hubbard symmetry lines

The field is a coefficient in the Gibbs exponent. It stays fixed
even when the inverse temperature is zero. For spin the positive
overlap gives both spectral estimates. The partial particle–hole
transformation identifies the charge spectrum with the spin spectrum
at the opposite sign of the interaction.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian Kpz.Yangian.Corrected
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.Hubbard


open Kpz.ThermalCurrent Kpz.ThermalCorrected Kpz.ThermalOrder

variable (U z β : ℝ)

theorem spin_arcs (hU : U ≠ 0) {v : Fin 3 → ℝ} (hv : FiniteRow.component spin v ≠ 0) :
    let h := hubbard_isotropic U 0
    let A := polarCharge (hubbard U 0) β (chemical_conserved U 0 z) (chemical_real z)
      (FiniteRow.component spin v) (h.component_conserved v) (h.component_trace v) hv
    Arcs A.spectrum.symm.currentMass := by
  have h₁ : Commute (chemical z) (ends U 0).first := Commute.zero_right _
  have h₂ : Commute (chemical z) (ends U 0).last := (chemical_commutes U z).symm
  have hL := spinResponse_pos U z β hU
  rw [spinResponse] at hL
  exact (field_arcs (hubbard_isotropic U 0) (spin_boundary U 0 hU) (spin_passes U (2/U))
    (fun c => match c with | none => Nat.le_succ 1 | some _ => le_rfl) spin_ne
    (neutral_spin U z) (chemical_conserved U 0 z) (β:=β) (.inr ⟨h₁,h₂⟩) hv).2
    (right_ne_zero_of_mul hL.ne')

/-- Every spin direction at zero magnetic field and arbitrary chemical parameter. -/
theorem spin_field_laws (hU : U ≠ 0) {v : Fin 3 → ℝ} (hv : FiniteRow.component spin v ≠ 0) :
    FieldLaws (hubbard U 0) β (chemical z) (FiniteRow.component spin v) := by
  have h := hubbard_isotropic U 0
  exact FieldLaws.of_arcs ⟨chemical_real z,chemical_conserved U 0 z⟩
    (h.component_conserved v) (h.component_trace v) hv (h.component_herm v)
    (fun _ => (neutral_spin U z).field_zero h β _ _ v) (spin_arcs U z β hU hv)

theorem hubbardField_zero : hubbardField U 0 = hubbard U 0 := by
  have he : fieldSite U 0 = onsite U 0 := by simp [fieldSite,onsite]
  have h {x y : One 4} (hx : xᴴ = x) (hy : yᴴ = y) (e : x = y) :
      electronChain x hx = electronChain y hy := by subst y; rfl
  exact h _ _ he

theorem magnetic_eq : magnetic z = (2*(z:ℂ)) • spin 2 := by
  rw [magnetic,show spin 2 = (2:ℂ)⁻¹ • cast weight from rfl,smul_smul]
  congr 1
  ring

theorem magnetic_admissible : Admissible (hubbard U 0) (magnetic z) := by
  rw [magnetic_eq]
  have h := hubbard_isotropic U 0
  constructor
  · rw [conjTranspose_smul,h.herm]
    simp
  · rw [Bond.Conserves,loc_smul,loc_smul,← smul_add]
    exact Commute.smul_right (h.conserves 2) _

theorem number_conserved_zero : (hubbard U 0).Conserves number := by
  rw [← hubbardField_zero]
  exact number_conserved U 0

theorem exchange_zero : Equivalent (hubbard (-U) 0) (hubbard U 0) (spin 2) number exchangeAll := by
  have h := exchange_chains (-U) 0
  rwa [neg_neg,hubbardField_zero] at h

theorem number_mean (n : ℕ) (j : Fin (n+1)) :
    gibbs (fieldEnergy (hubbard U 0) β (magnetic z) n) 1 (loc j number) = 0 :=
  (exchange_zero U).polar_zero (fun _ i => exchange_chemical z i)
    (fun _ _ => (neutral_spin (-U) z).field_basis_zero (hubbard_isotropic (-U) 0) β _ _ 2) n j

theorem charge_spectrum :
    let h := hubbard_isotropic (-U) 0
    let m := magnetic_admissible U z
    let A := polarCharge (hubbard U 0) β m.conserved m.herm number (number_conserved_zero U) number_trace number_ne
    let D := polarCharge (hubbard (-U) 0) β (chemical_conserved (-U) 0 z) (chemical_real z)
      (spin 2) (h.conserves 2) (h.basis_trace 2) spin_ne
    A.spectrum.symm = D.spectrum.symm := by
  intro h m A D
  let G := GibbsLimit.polar (hubbard U 0) β m.conserved m.herm
  let F := GibbsLimit.polar (hubbard (-U) 0) β (chemical_conserved (-U) 0 z) (chemical_real z)
  apply Charge.symm_eq_of_correlation
  refine correlation_ext fun t x => ?_
  have h₁ := G.polarSpin_limit number (number_conserved_zero U)
    (G.susceptibility_positive _ number_trace number_ne) number_real (fun _ => number_mean U z β _ _) t x
  have h₂ := F.polarSpin_limit (spin 2) (h.conserves 2)
    (F.susceptibility_positive _ (h.basis_trace 2) spin_ne) (h.herm 2)
    (fun _ => (neutral_spin (-U) z).field_basis_zero h β _ _ 2) t x
  exact tendsto_nhds_unique h₁ (h₂.congr'
    ((exchange_zero U).polar_spin (fun _ i => exchange_chemical z i) t x))

/-- The charge at half filling and arbitrary magnetic parameter. -/
theorem charge_field_laws (hU : U ≠ 0) :
    FieldLaws (hubbard U 0) β (magnetic z) number := by
  refine FieldLaws.of_arcs (magnetic_admissible U z) (number_conserved_zero U)
    number_trace number_ne number_real (fun _ => number_mean U z β _ _) ?_
  rw [charge_spectrum]
  have hv : FiniteRow.component spin (Pi.single 2 1) = spin 2 := by simp [FiniteRow.component]
  have hs := spin_arcs (-U) z β (neg_ne_zero.mpr hU) (v:=Pi.single 2 1) (by rw [hv]; exact spin_ne)
  dsimp only at hs
  simpa only [hv] using hs

end Kpz.Hubbard
