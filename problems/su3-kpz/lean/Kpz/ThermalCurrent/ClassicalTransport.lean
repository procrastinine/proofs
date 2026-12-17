import Kpz.ThermalCurrent.PowerTransport
import Kpz.ThermalCurrent.VertexRayBondB
import Kpz.ThermalCurrent.VertexRayBondC
import Kpz.ThermalCurrent.VertexRayTypeB
import Kpz.ThermalCurrent.VertexRaySymplectic

/-!
# Finite-temperature transport for spinor and symplectic sites

For each of these sites the highest weight gives two pieces of data.
One is a regular square of the physical representation. The other is a
grading for the auxiliary representations. The conclusion for a general
site with these data separates the classification of interactions from
the transport law for a specified Hamiltonian.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.Yangian Kpz.ThermalTransport
open Filter Kpz.ThermalRegister Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

open Kpz.Yangian.Periodic Kpz.ThermalRegister.Casimir Kpz.Yangian.Columns

variable {N d : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    {L J : Type} [Fintype L] [Fintype J] {ρ : L → ℝ}

/-- For a fixed site, every passing Hermitian interaction belongs to
one affine family. All its nonscalar members have the three-halves law
in every spin direction at every finite inverse temperature. -/
theorem GradedSite.classification [Nonempty J] {U : RootBasis V L J}
    (rows : GradedSite V) (h : RootFrame U ρ) (hq : Nonempty (RationalSquare V)) :
    ∃ (Q : RationalSquare V),
      (∀ (k : Two d) (σ : ℝ) (y : Fin N → ℝ), y ≠ 0 →
        ((Invariant V k ∧ kᴴ = k ∧ Test V k σ (V.act y)) ↔ ∃ μ, k = Q.interaction σ μ)) ∧
      (∀ (σ μ β : ℝ) (v : Fin N → ℝ), v ≠ 0 →
        (ThreeHalves (openBond (Q.interaction_herm σ μ)) (V.act v) β ↔ σ ≠ 0)) := by
  obtain ⟨Q⟩ := hq
  exact ⟨Q,fun _ _ _ hy => Q.classify hy,fun σ μ β _ hv => rows.family h Q σ μ hv β⟩

variable {n r : ℕ} [NeZero n] {U : RootBasis V (Fin n) J}
    {ρ₀ : Fin n → ℝ} {δ : ℝ} {x : Matrix (Fin d) Unit ℂ}

theorem OddFrame.rows (D : OddFrame U) (H : RootFrame U ρ₀) (hn : 2 ≤ n)
    (hx : U.HighestColumn (fun _ => 1/2) x) : GradedSite V := by
  have : Nonempty J := ⟨(D.short 0).choose⟩
  obtain ⟨m,ν,S⟩ := D.site H hn hx
  exact S.rows

theorem SymplecticFrame.rows (D : SymplecticFrame U δ) (H : RootFrame U ρ₀)
    (hx : U.HighestColumn (fundamental n δ r) x) : GradedSite V := by
  have : Nonempty J := ⟨(D.long 0).choose⟩
  obtain ⟨m,ν,S⟩ := D.site H hx
  exact S.rows

end Kpz.ThermalCurrent
