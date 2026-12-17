import Kpz.YangianEnergy.SeamCharge
import Kpz.YangianEnergy.SeamPair
import Kpz.YangianEnergy.CellDecay

/-!
# End corrections for finite-range Gibbs states

Grouping nearby sites into cells preserves the canonical covariance.
This gives bounds for both kinds of terms produced by the commutator
of an ordered spin with a boundary perturbation.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.ThermalHierarchy
open scoped Topology Matrix.Norms.L2Operator

namespace Kpz.Yangian

open Periodic Cells Kpz.ThermalState Kpz.ThermalState.Block

variable {N d m n L : ℕ} [NeZero d] [NeZero L] {G : LieAlg N} {V : Rep G (Fin d)}
    {h : Two d} {q : One d} {σ : ℝ} {v : Fin N → ℝ}

variable [NeZero m] {x : Flows} {s r : ℕ}

namespace Cells

/-- The observable has a buffer of at least twice the specified length
on both sides, measured in cells. -/
structure Middle (m L s : ℕ) [NeZero m] [NeZero L] (A : Obs d (m*L)) : Prop where
  positive : 1 ≤ s
  fits : 4*s ≤ L
  before : Before (L-2*s) (cellMap d m L A)
  after : After (2*s) (cellMap d m L A)

end Cells

namespace RationalSquare

variable (Q : RationalSquare V) (hx : width x ≤ m)
include hx

theorem boundary_decay :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ {L s r : ℕ} [NeZero L] {A X : Obs d (m*L)}, Middle m L s A →
        r < m → Periodic.Around 0 r X →
        ‖canonical (Q.flow (m*L) x) A X‖ ≤ C * ρ^s * ‖X‖ * ‖A‖ := by
  let H := (Q.localTerm hx).bond
  obtain ⟨C,ρ,hc,hp,hr,he⟩ := seam_canonical (d^m) ‖H‖ (norm_nonneg _)
  refine ⟨C,ρ,hc,hp,hr,?_⟩
  intro L s r inst A X ha h₀ hX
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  have hs := ha.positive
  have hn := ha.fits
  have hL : 4 ≤ n+1 := by omega
  have h := he (Q.localTerm hx).bond_herm le_rfl hL (seam_support h₀ hX)
    (r := s) (by omega) hs (ha.before.weaken (by omega)) (ha.after.weaken (by omega))
  unfold cellMap at h
  rw [coe_reindexAlgEquiv,reindex_norm,reindex_norm] at h
  rw [← canonical_change _ (pack d m (n+1)), Q.flow_grouped hx hL]
  exact h

theorem charged_decay (v : Fin N → ℝ) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ {L s r : ℕ} [NeZero L] {A X : Obs d (m*L)}, Middle m L s A →
        r < m → Periodic.Around 0 r X → gibbs (Q.flow (m*L) x) 1 X = 0 →
        ‖canonical (Q.flow (m*L) x) A (charge (V.act v) * X)‖ ≤
          C * ρ^s * (1+‖charge (L := m*L) (V.act v)‖^2) * ‖X‖ * ‖A‖ := by
  let H := (Q.localTerm hx).bond
  let Y := (spinTerm (V.act v) (V.act_herm v) m).bond
  obtain ⟨C,ρ,hc,hp,hr,he⟩ := seam_charge (d^m) (Q.localTerm hx).bond_herm
    (spinTerm (V.act v) (V.act_herm v) m).bond_herm
  refine ⟨C,ρ,hc,hp,hr,?_⟩
  intro L s r inst A X ha h₀ hX hz
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  have hs := ha.positive
  have hn := ha.fits
  have hL : 4 ≤ n+1 := by omega
  let e := pack d m (n+1)
  have hY : reindex e e (charge (V.act v)) =
      hamiltonian hL Y := (spinTerm (V.act v) (V.act_herm v) m).grouped hL
  have hH : reindex e e (Q.flow (m*(n+1)) x) = hamiltonian hL H := Q.flow_grouped hx hL
  have hh : Commute (hamiltonian hL H) (hamiltonian hL Y) := by
    rw [← hY,← hH]
    exact (Q.flow_direction x v).map (cellMap d m (n+1))
  have hq : gibbs (hamiltonian hL H) 1 (hamiltonian hL Y) = 0 := by
    rw [← hY,← hH,gibbs_change]
    exact gibbs_charge (Q.flow_spin x) v 1
  have hz' : gibbs (hamiltonian hL H) 1 (cellMap d m (n+1) X) = 0 := by
    rw [← hH,cellMap,coe_reindexAlgEquiv,gibbs_change]
    exact hz
  have h := he hL (seam_support h₀ hX) (by omega) hs ha.before ha.after hh hq hz'
  change ‖canonical (hamiltonian hL H) (reindex e e A) (hamiltonian hL Y * reindex e e X)‖ ≤
    C * ρ^s * (1+‖hamiltonian hL Y‖^2) * ‖reindex e e X‖ * ‖reindex e e A‖ at h
  rw [← hH,← hY,← product_change, canonical_change, reindex_norm,reindex_norm,reindex_norm] at h
  exact h

end RationalSquare
end Kpz.Yangian
