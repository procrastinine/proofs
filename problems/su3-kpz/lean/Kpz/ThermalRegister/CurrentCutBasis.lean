import Kpz.ThermalRegister.CurrentIsotype
import Kpz.ThermalCurrent.VertexReachAbsorption
import Kpz.ThermalTransport.RegisterMean
import Kpz.ThermalCurrent.LaxCut
import Kpz.ThermalCurrent.Early
import Kpz.Yangian.QuadraticCost

/-!
# The quadratic register as a physical cut

The finite register mean is zero on each adjoint component.
This uses the adjoint Casimir directly and works with repeated
copies of that representation.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable [NeZero d] {η : Bond d} {h : Two d} {σ β : ℝ} {v y : Fin N → ℝ}
open Kpz.Profile (normalizedHS normalizedHS_nonneg)
open Kpz.ThermalCurrent.Quadratic
variable {s : ℕ} {h₀ u : ℝ} {W : Obs d n} {P : Quadratic V α s h₀}
    {Q ρ : Mat α} {L : Law} {z : ℂ}


open Kpz.ThermalTransport

variable [Nonempty α] {R : Gate α d} {q : One d}

lemma prefix_cost (hR : Commute R.R (auxHom α (Fin d) Q + siteHom α (Fin d) q))
    {j n : ℕ} (hj : j ≤ n) :
    ‖prefixRegister R Q n j - auxHom α _ Q‖ ≤ j * (2 * ‖q‖) := by
  let F : Joint α d j →⋆ₐ[ℂ] Joint α d n :=
    { pad n 0 with
      map_one' := pad_one
      map_zero' := map_zero (pad n 0)
      map_mul' := fun X Y => pad_mul X Y (by omega)
      commutes' := by
        intro c
        rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
        exact (map_smul (pad n 0) c (1 : Joint α d j)).trans (congrArg (c • ·) pad_one)
      map_star' := fun X => pad_star X }
  have hs := NonUnitalStarAlgHom.norm_apply_le F (registerSweep R Q j - auxHom α _ Q)
  change ‖pad n 0 (_-_)‖ ≤ _ at hs
  rw [map_sub,pad_aux,← prefixRegister_eq_pad R Q hj] at hs
  exact hs.trans ((sweep_cost R Q j).trans
    (mul_le_mul_of_nonneg_left (vertex_cost_le hR) (by positivity)))

omit [NeZero d] [Nonempty α] in
lemma generator_commutator (P : Quadratic V α s h₀) (v : Fin N → ℝ) :
    CommutatorDirection P.T (generator P v) :=
  ⟨G.Cadj,Complex.ofReal_ne_zero.mpr G.Cadj_pos.ne',
    fun i => adM (P.T i) (generator P v),isotype_eigen (generator_mem P v)⟩

omit [Nonempty α] in
lemma conserved_rotations (P : Quadratic V α s h₀) (he : η.h = toCfg h)
    (hi : Invariant V h) (u : ℝ) :
    ConservedRotations η (P.gate u) V.T P.T :=
  ⟨invariant_conserves_basis he hi,P.rotate u⟩

lemma generator_realized (P : Quadratic V α s h₀) (hv : 0 < V.cT)
    (B : RationalSquare V) (he : η.h = toCfg h)
    (hi : Invariant V h) (hy : y ≠ 0) (ht : Test V h σ (V.act y))
    (g : GibbsLimit η β) (hp : 0 < g.susceptibility (V.act v)) (u : ℝ) :
    ∃ X : g.PhysicalCut (V.act v), Realizes (P.gate u) (generator P v) X := by
  obtain ⟨T,_⟩ := P.train_exact B he hi hy ht u
  obtain ⟨X,h₁,h₂,h₃⟩ := (P.fresh hv u η β).physicalCut T g
    (invariant_conserves he hi v) hp (rotate_generator P u v)
  exact ⟨X,h₁,h₂,h₃⟩

end Kpz.ThermalRegister.Response

