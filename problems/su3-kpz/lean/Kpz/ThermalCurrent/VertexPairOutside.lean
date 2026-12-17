import Kpz.ThermalCurrent.VertexFlowOutside
import Kpz.ThermalCurrent.VertexPairFlow

/-!
# A local pair criterion for the exterior estimate

A uniform bound on the rescaled coupling gives the required small
commutators. Reality of the auxiliary spin follows from reality of
the pair and of a physical spin direction.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Turn Sparse Kpz.ThermalRegister

theorem pair_outside [NeZero d] {η : Bond d}
    {S : Kpz.LaxFamily.Setting N d} {B C : ℝ} (he : η.h = toCfg S.h)
    (v : Fin N → ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧
      ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
      {A : Rep S.𝔤 α} {R : Gate α d} {s : ℕ} {σ : ℝ},
      1 ≤ s → 0 < σ → (s:ℝ) ≤ C*σ → ‖scaledPair A S.V σ‖ ≤ B →
      Turn.Valid R.R →
      (∃ z : ℂ, ‖z‖ = 1 ∧
        ‖R.R - z • flow (((Real.pi:ℂ) * Complex.I) • scaledPair A S.V σ) 1‖ ≤ B/σ) →
      Rotates R A S.V → LaxData.Sectors A.T → A.cT ≠ 0 →
      ∀ {y : Fin N → ℝ} {W : Matrix α α ℂ} {θ : One d},
      y ≠ 0 → W * Wᴴ = 1 → θ * θᴴ = 1 → twist (W ⊗ₖ θ) R.R = -R.R →
      twist (tp θ) η.h = η.h → twist θ (S.V.act y) = S.V.act y →
      twist (W ⊗ₖ θ) (pairX A S.V) = pairX A S.V →
      ∀ β : ℝ, OutsideBound η β (S.V.act v) R s D 6 := by
  have hK := pairFlowCost_nonneg S.V hB
  let M := (B + pairFlowCost S.V B)*C
  obtain ⟨D,hD,h⟩ := flow_outside he v (show 0 ≤ M by unfold M; positivity)
  refine ⟨D,hD,?_⟩
  intro α _ _ _ A R s σ hs hσ hratio hb hr hp hrot Sec ha y W θ hy hw ht hR hh hq hX
  obtain ⟨z,hu,hp⟩ := hp
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hd : (B + pairFlowCost S.V B) / σ ≤ M/s := by
    rw [div_le_div_iff₀ hσ hs']
    unfold M
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hratio (by positivity)
  have hp' := hp.trans ((div_le_div_of_nonneg_right (le_add_of_nonneg_right hK) hσ.le).trans hd)
  have hc (a b : Fin N) : ‖adM (flowCoeff A σ a) (flowCoeff A σ b)‖ ≤ M/s :=
    (flowCoeff_comm S.cV_pos.ne' hσ hb a b).trans
      ((div_le_div_of_nonneg_right (le_add_of_nonneg_left hB) hσ.le).trans hd)
  exact h hs (pair_flow A S.V σ) hr (pair_flow_skew A S.V σ) hu hp' hc hrot Sec ha
    hy hw ht hR hh hq (pair_twist_aux S.cV_pos.ne' hw ht hX hq)

end Kpz.ThermalCurrent
