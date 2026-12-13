import Kpz.Profile.ScatterLocalReal
import Kpz.Rows.Commute

/-!
# Local matrix elements of a product of real rows

The two factors act on distinct auxiliary registers. The ordered
matrix product, up to a scalar, determines the result by conjugating
the tested observable and taking the normalized auxiliary trace.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.LaxFamily
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

open Cut

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {n d a s r : ℕ} [NeZero d]

lemma firstGate_Ug (G : Gate ι d) (r : ℕ) :
    eA2 ι (G.Ug (r := r)) = (firstGate G).Ug := by
  rw [firstGate, spectatorGate_Ug]
  ext ⟨⟨a,b⟩,x⟩ ⟨⟨p,q⟩,y⟩
  rw [eA2_apply, extend_entry, auxHom_apply, kronecker_apply, Matrix.one_apply]
  rfl

lemma lastGate_Ug (G : Gate ι d) (r : ℕ) :
    eB2 ι (G.Ug (r := r)) = (lastGate G).Ug := by
  rw [lastGate, spectatorGate_Ug]
  ext ⟨⟨a,b⟩,x⟩ ⟨⟨p,q⟩,y⟩
  rw [eB2_apply, extend_entry, siteHom_apply, kronecker_apply, Matrix.one_apply, mul_comm]
  rfl

def intervalTest (A : Matrix (Cfg d r) (Cfg d r) ℂ)
    (X : Matrix (ι × Cfg d r) (ι × Cfg d r) ℂ) :=
  ((d:ℂ)^r)⁻¹ * ((Fintype.card ι : ℂ)⁻¹ * trace (siteHom ι (Cfg d r) Aᴴ * X))

lemma intervalTest_real (G : Gate ι d) (p : ℤ)
    (A B : Matrix (Cfg d r) (Cfg d r) ℂ) :
    intervalTest A (localConjugate G B) = ⟪emb p r A, G.Trow (emb p r B)⟫_ℂ :=
  (G.row_def p A B).symm

lemma product_inner (G H : Gate ι d) (p : ℤ)
    (A B : Matrix (Cfg d r) (Cfg d r) ℂ) :
    let M := (firstGate G).Ug (r := r) * (lastGate H).Ug
    ⟪emb p r A, H.Trow (G.Trow (emb p r B))⟫_ℂ =
      intervalTest A (Mᴴ * siteHom (ι × ι) (Cfg d r) B * M) := by
  have h := emb_mem_Iic p r B
  rw [inner_emb_left, H.toMat_Trow (G.Trow_mem_Iic h), G.toMat_Trow h, toMat_emb,
    inner_emb, TcU_comp', firstGate_Ug, lastGate_Ug, trace_mul_ptrA]
  rfl

lemma product_row_unitary (G H : Gate ι d) (r : ℕ) :
    let M := G.Ug (r := r) * H.Ug
    Mᴴ * M = 1 := by
  dsimp only
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc G.Ugᴴ,
    G.Ug_unitary.1, Matrix.one_mul, H.Ug_unitary.1]

namespace RectangleModule

variable (R : RectangleModule ι d a s)
  (S : Kpz.LaxFamily.Setting n d) (hS : IsDefiningSU S)
  (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)

def doubleRow (u v : ℂ) (r : ℕ) := polynomialRow R.pairA u r * polynomialRow R.pairB v r

include ha₀ ha hs in
lemma doubleRow_unit {u v : ℂ} (hu : u ∈ strip) (hv : v ∈ strip) (r : ℕ) :
    IsUnit (R.doubleRow u v r) :=
  (polynomialRow_unit (R.pairA_quadratic ha.le) (width_ge_one ha₀ hs) hu r).mul
    (polynomialRow_unit (R.pairB_quadratic ha.le) (width_ge_one ha₀ hs) hv r)

def productKernel (A B : Matrix (Cfg d r) (Cfg d r) ℂ) (u v : ℂ) :=
  intervalTest A (inverseAction (R.doubleRow u v r) (siteHom (ι × ι) _ B))

include hs in
theorem productKernel_real (p : ℤ) (A B : Matrix (Cfg d r) (Cfg d r) ℂ) (u v : ℝ) :
    R.productKernel A B u v =
      ⟪emb p r A, (R.realGate S hS ha.le ha₀ v).Trow
        ((R.realGate S hS ha.le ha₀ u).Trow (emb p r B))⟫_ℂ := by
  rw [productKernel, product_inner]
  apply congrArg (intervalTest A)
  let c (w : ℝ) := ((Real.sqrt (w ^ 2 + halfWidth a s ^ 2))⁻¹ : ℂ) ^ (lI r).length
  refine inverseAction_scaled (c := c u * c v) (R.doubleRow_unit ha₀ ha hs (strip_real u) (strip_real v) r)
    (product_row_unitary _ _ r) ?_ _
  rw [firstGate, lastGate, R.lifted_row S hS ha₀ ha, R.lifted_row S hS ha₀ ha,
    smul_mul_smul_comm]
  rfl

end RectangleModule

end Kpz.Profile.Scatter
