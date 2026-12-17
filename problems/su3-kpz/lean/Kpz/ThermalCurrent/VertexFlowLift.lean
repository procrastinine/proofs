import Kpz.ThermalCurrent.VertexFlowProduct
import Kpz.ThermalCurrent.VertexScaledPair
import Kpz.ThermalCurrent.VertexSpectator

/-!
# Embedding the one-site exponential comparison
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Turn

variable {R : Gate α d} {E S U : Finset (Fin n)} {i : Fin n}
    {X : Obs d n} {Y : Joint α d n}

variable {Z : Matrix (α × Fin d) (α × Fin d) ℂ} {z : ℂ} {δ : ℝ}

theorem valid_vertex (hu : Valid R.R) (i : Fin n) : Valid (R.Rg i) := by
  refine ⟨?_,(R.Rg_unitary i).1⟩
  change (thA i R.R)ᴴ = -(thA i R.R)
  rw [← thA_conjTranspose,hu.1,map_neg]

theorem skew_vertex (hz : Zᴴ = -Z) (i : Fin n) : (thA i Z)ᴴ = -thA i Z := by
  rw [← thA_conjTranspose,hz,map_neg]

theorem map_flow {τ ι : Type} [Fintype τ] [DecidableEq τ] [Fintype ι] [DecidableEq ι]
    (F : Matrix τ τ ℂ →ₐ[ℂ] Matrix ι ι ℂ) (Z : Matrix τ τ ℂ) :
    F (flow Z 1) = flow (F Z) 1 := by
  rw [flow_one,flow_one]
  exact NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) F
    F.toLinearMap.continuous_of_finiteDimensional Z
    ((NormedSpace.expSeries_radius_eq_top ℂ (Matrix τ τ ℂ)).symm ▸ edist_lt_top _ _)

theorem embed_flow (hp : ‖R.R - z • flow Z 1‖ ≤ δ) (i : Fin n) :
    ‖R.Rg i - z • flow (thA i Z) 1‖ ≤ δ := by
  change ‖thA i R.R - z • flow (thA i Z) 1‖ ≤ δ
  rw [← map_flow,← map_smul,← map_sub]
  exact (norm_vertex i _).trans hp

theorem lift_flow {γ : Type} [Fintype γ] [DecidableEq γ] (hp : ‖R.Rg i - z • flow Y 1‖ ≤ δ) :
    ‖eA2 γ (R.Rg i) - z • flow (eA2 γ Y) 1‖ ≤ δ := by
  rw [← map_flow,← map_smul,← map_sub]
  exact (norm_eA2 γ _).trans hp

end Turn
end Kpz.ThermalCurrent
