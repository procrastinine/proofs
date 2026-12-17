import Kpz.ThermalCurrent.VertexQuadraticCellBound

/-!
# Stationarity for a higher-flow Gibbs state

All the spins in a cell rotate together. Their joint representation
may be reducible. Conservation of this action and the two endpoint
estimates suffice to construct the stationary density.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic

open Kpz.ThermalRegister Kpz.ThermalRegister.Casimir

variable {M : Fin N → Mat α}

open Kpz.Lax Kpz.Setting Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder InnerProductSpace

variable {ρ X Y : Mat α}

open Kpz.ThermalRegister.Response Kpz.ThermalHierarchy Kpz.ThermalTransport
open Kpz.Yangian.Cells Kpz.Yangian.Cells.Displacement

open Endpoint

/-- The ordinary renewal law has a normalized stationary density.
In addition to two-sided order bounds, all two-letter derivatives
of its tracial correction are bounded in operator norm. -/
theorem cell_equilibrium [NeZero d] (hv : 0 < V.cT) (hh : 0 < h)
    (Q : RationalSquare V) {m : ℕ} [NeZero m] {c : Flows}
    (hc : Periodic.width c + 1 ≤ m) (β : ℝ) (S : Scale (Z (Q.cellEnergy hc) β)) :
    ∃ K T : ℝ, 0 < K ∧ 0 < T ∧
      ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
        {s : ℕ} (P : Quadratic V α s h), 1 ≤ s → ∀ u : ℝ, (s:ℝ) ≤ u → (s:ℝ)/u ≤ T →
        ∃ ρ : Mat α, (P.cell m u).Equilibrium (Q.cellEnergy hc) β (law (Q.cellEnergy hc) β S) ρ ∧ ntr ρ = 1 ∧
          (∀ i, Commute ρ (P.T i)) ∧
          Smooth (alphabet P) (s:ℝ)⁻¹ (ρ - 1) (K*((s:ℝ)/u)^2) := by
  let η := Q.cellEnergy hc
  obtain ⟨D,hD,hc₀⟩ := Endpoint.cell_coupling hv hh Q hc
  have hb : 0 ≤ sizeBound η β D := by
    have hu := localityFactor_pos η β
    unfold sizeBound
    positivity
  obtain ⟨T,hT,hs'⟩ := threshold (show 0 < 1 + sizeBound η β D by positivity)
  refine ⟨4*(1+sizeBound η β D),T,by positivity,hT,?_⟩
  intro α _ _ _ s P hs u hu ht'
  have hu' : 0 < u := lt_of_lt_of_le (by exact_mod_cast hs) hu
  have hε : 0 ≤ (s:ℝ)⁻¹ := by positivity
  obtain ⟨E,hE⟩ := hc₀ P hs u hu
  have hz : sizeBound η β (D*((s:ℝ)/u)^2) ≤ (1+sizeBound η β D) * ((s:ℝ)/u)^2 := by
    rw [show sizeBound η β (D*((s:ℝ)/u)^2) = sizeBound η β D * ((s:ℝ)/u)^2 by
      unfold sizeBound; ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hs₀ := Q.conserves_cell hc
  obtain ⟨ρ,hρ,hn,hf,hl⟩ := hE.incoming hs₀ β S hε (hz.trans (hs' _ (by positivity) ht'))
  refine ⟨ρ,identifies (P.cell m u) hl hf hs₀,hn,hρ.2.1,hρ.2.2.mono hε ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hz (by norm_num)

end Quadratic
end Kpz.ThermalCurrent
