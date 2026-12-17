import Kpz.YangianEnergy.SawResponse

/-!
# Exponential control of a boost on rings of cells

Centre an arbitrary local test between two buffers. The seam flux
fits inside the first and last cell, so the canonical covariance
estimate applies uniformly in a bounded uniform spin field.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy

open Periodic Cells
open scoped Matrix.Norms.L2Operator

namespace RationalSquare

variable {N d m L : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) {x : Flows}

theorem cell_decay (hx : 2 * width x < m) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
    ∀ {L : ℕ} [NeZero L], 4 ≤ L → ∀ {r s : ℕ} {j : Fin (m*L)} {A : Obs d (m*L)},
      r < m → 1 ≤ s → 2*s ≤ L → m*(s+1) ≤ j.val → j.val + m*(s+1) ≤ m*L →
      Periodic.Around j r A → ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
      ‖canonical (tilt (Q.flow (m*L) x) 1 (charge (V.act v)) b) A (Q.seamFlux x)‖ ≤
        C * ρ^s * ‖Q.seamFlux (L := m*L) x‖ * ‖A‖ := by
  have hm : width x ≤ m := by omega
  let H := (Q.localTerm hm).bond
  let Y := (spinTerm (V.act v) (V.act_herm v) m).bond
  obtain ⟨C,ρ,hc,hp,hr,he⟩ := seam_canonical (d^m) (‖H‖+‖Y‖) (by positivity)
  refine ⟨C,ρ,hc,hp,hr,?_⟩
  intro L _ hL r s j A h₁ h₂ h₃ h₄ h₅ ha b hb hb'
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  have hh : (tilt H 1 Y b)ᴴ = tilt H 1 Y b :=
    tilt_herm (Q.localTerm hm).bond_herm (spinTerm (V.act v) (V.act_herm v) m).bond_herm 1 b
  have hk : ‖tilt H 1 Y b‖ ≤ ‖H‖+‖Y‖ := by
    simpa only [abs_one, one_mul] using tilt_norm H Y (T := 1) (by norm_num : |(1:ℝ)| ≤ 1)
      (show |b| ≤ 1 by rwa [abs_of_nonneg hb])
  have hY : reindex (pack d m (n+1)) (pack d m (n+1)) (charge (V.act v)) =
      hamiltonian hL Y := (spinTerm (V.act v) (V.act_herm v) m).grouped hL
  have hL' := hL.trans (Nat.le_mul_of_pos_left (n+1) (NeZero.pos m))
  have hX := seam_support hx (Q.seamFlux_around hL' x)
  obtain ⟨hA,hA'⟩ := middle_support h₁ h₄ h₅ ha
  have h := he hh hk hL hX h₃ h₂ hA hA'
  unfold cellMap at h
  rw [coe_reindexAlgEquiv, reindex_norm, reindex_norm] at h
  rw [← canonical_change _ (pack d m (n+1)), tilt_reindex, Q.flow_grouped hm hL, hY,
    tilt_hamiltonian]
  exact h

end RationalSquare
end Kpz.Yangian
