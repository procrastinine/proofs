import Kpz.ThermalCurrent.VertexFlowState
import Kpz.ThermalRegister.CurrentDual
import Kpz.ThermalCurrent.VertexBlocks

/-!
# The exterior estimate for gates approximated by an exponential

The gate need not have two eigenvalues. We use approximate rotation
by a linear coupling, a small commutator for its coefficients, and a
compatible conjugation on the physical and auxiliary spins.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Turn Sparse Kpz.ThermalRegister Kpz.ThermalState.Block
open scoped MatrixOrder ComplexOrder

theorem flow_outside [NeZero d] {η : Bond d}
    {S : Kpz.LaxFamily.Setting N d} {M : ℝ} (he : η.h = toCfg S.h)
    (v : Fin N → ℝ) (hM : 0 ≤ M) :
    ∃ D : ℝ, 0 < D ∧
      ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
      {A : Rep S.𝔤 α} {R : Gate α d} {H : Fin N → Matrix α α ℂ}
      {Z : Sparse.Local α d} {c z : ℂ} {s : ℕ}, 1 ≤ s →
      LocalForm S.V H c Z → Turn.Valid R.R → Zᴴ = -Z → ‖z‖ = 1 →
      ‖R.R - z • flow Z 1‖ ≤ M/s → (∀ a b, ‖adM (H a) (H b)‖ ≤ M/s) →
      Rotates R A S.V → LaxData.Sectors A.T → A.cT ≠ 0 →
      ∀ {y : Fin N → ℝ} {W : Matrix α α ℂ} {θ : One d},
      y ≠ 0 → W * Wᴴ = 1 → θ * θᴴ = 1 → twist (W ⊗ₖ θ) R.R = -R.R →
      twist (tp θ) η.h = η.h → twist θ (S.V.act y) = S.V.act y →
      twist W (A.act y) = A.act y →
      ∀ β : ℝ, OutsideBound η β (S.V.act v) R s D 6 := by
  obtain ⟨T,ht⟩ := current_dual he
  refine ⟨_,flowStateCost_pos η S.V hM T v,?_⟩
  intro α _ _ _ A R H Z c z s hs h hr hz hu hp hc hrot Sec ha y W θ hy hw ht' hR hh hq hA β
    k _ m hsize
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hi := mark_invariant he S.h_inv β m
  have hP := Mark.nonnegative η β m
  refine flow_state he S.h_inv ht S.cV_pos hM hs' h hr hz hu hp hc
    hP (Mark.normalized η β m) hi (Mark.bounds m) ?_ v k hsize
  exact currentOut_zero hrot hi (Matrix.nonneg_iff_posSemidef.mp hP).isHermitian
    (invariant_conserves_basis he S.h_inv) (Mark.bounds m) Sec ha hy hw ht' hR hh
    (twist_mark ht' hh β m) hq hA

end Kpz.ThermalCurrent
