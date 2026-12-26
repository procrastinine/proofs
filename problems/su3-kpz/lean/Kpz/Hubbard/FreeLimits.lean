import Kpz.Hubbard.FreeTransfer

/-!
# Bulk limits for spin and charge in the Hubbard model

These limits identify both measurements on the finite intervals,
including their last on-site terms, with the correlation and the
integrated current in the spectral laws.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian Kpz.Yangian.Corrected
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.Hubbard


open Kpz.ThermalOrder

variable (U z β : ℝ)

theorem free_limits {p q : One 4} (h : FieldLaws (hubbard U 0) β p q)
    (hs : ∀ t x, Tendsto (fun n => freeSpin U β p q t x n -
      polarSpin (hubbard U 0) β p q t x n) atTop (𝓝 0))
    (hf : ∀ t, Tendsto (fun n => freeTransfer U β p q t n -
      polarTransfer (hubbard U 0) β p q t n) atTop (𝓝 0)) :
    (∀ t x, Tendsto (freeSpin U β p q t x) atTop
      (𝓝 (limUnder atTop (polarSpin (hubbard U 0) β p q t x)))) ∧
    (∀ t, Tendsto (freeTransfer U β p q t) atTop
      (𝓝 (limUnder atTop (polarTransfer (hubbard U 0) β p q t)))) := by
  obtain ⟨_,_,_,_,h₁,h₂,_⟩ := h
  constructor
  · intro t x
    rw [(h₁ t x).limUnder_eq]
    simpa only [sub_add_cancel,zero_add] using (hs t x).add (h₁ t x)
  · intro t
    rw [(h₂ t).limUnder_eq]
    simpa only [sub_add_cancel,zero_add] using (hf t).add (h₂ t)

theorem spin_free_limits (hU : U ≠ 0) :
    (∀ t x, Tendsto (freeSpin U β (chemical z) (spin 2) t x) atTop
      (𝓝 (limUnder atTop (polarSpin (hubbard U 0) β (chemical z) (spin 2) t x)))) ∧
    (∀ t, Tendsto (freeTransfer U β (chemical z) (spin 2) t) atTop
      (𝓝 (limUnder atTop (polarTransfer (hubbard U 0) β (chemical z) (spin 2) t)))) := by
  have h := hubbard_isotropic U 0
  have hv : FiniteRow.component spin (Pi.single 2 1) = spin 2 := by simp [FiniteRow.component]
  have hl := spin_field_laws U z β hU (v:=Pi.single 2 1) (by rw [hv]; exact spin_ne)
  rw [hv] at hl
  exact free_limits U β hl (free_spin_difference U z β (h.herm 2))
    (spin_transfer_difference U z β (h.herm 2) (h.conserves 2))

theorem charge_free_limits (hU : U ≠ 0) :
    (∀ t x, Tendsto (freeSpin U β (magnetic z) number t x) atTop
      (𝓝 (limUnder atTop (polarSpin (hubbard U 0) β (magnetic z) number t x)))) ∧
    (∀ t, Tendsto (freeTransfer U β (magnetic z) number t) atTop
      (𝓝 (limUnder atTop (polarTransfer (hubbard U 0) β (magnetic z) number t)))) :=
  free_limits U β (charge_field_laws U z β hU) (free_number_difference U z β)
    (number_transfer_difference U z β)


end Kpz.Hubbard
