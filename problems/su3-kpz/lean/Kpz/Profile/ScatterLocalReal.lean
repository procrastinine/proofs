import Kpz.Profile.ScatterAffineRows

/-!
# Real restriction of the crossed trace

The exchange and its inverse enter the two sides of the finite
trace. On the real axis this gives the original crossed trace
and thus the inner product of two transported observables.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.LaxFamily
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

open Cut

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {n d a s r : ℕ} [NeZero d]

lemma localConjugate_adjoint (G : Gate ι d) (A : Matrix (Cfg d r) (Cfg d r) ℂ) :
    (localConjugate G A)ᴴ = localConjugate G Aᴴ := by
  rw [localConjugate, localConjugate, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_siteHom, Matrix.mul_assoc]

namespace RectangleModule

variable (R : RectangleModule ι d a s)
  (S : Kpz.LaxFamily.Setting n d) (hS : IsDefiningSU S)
  (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)

lemma lifted_row (f : Matrix ι ι ℂ →ₐ[ℂ] Matrix (ι × ι) (ι × ι) ℂ)
    (hf : ∀ A, (f A)ᴴ = f Aᴴ) (u : ℝ) (r : ℕ) :
    let c := ((Real.sqrt (u ^ 2 + halfWidth a s ^ 2))⁻¹ : ℂ)
    (spectatorGate f hf (R.realGate S hS ha.le ha₀ u)).Ug (r := r) =
      c ^ (lI r).length • polynomialRow (f.mapMatrix R.centered) u r := by
  apply Ug_scaled
  dsimp only [spectatorGate]
  rw [R.realGate_R, R.rof, map_smul, extend_flatten, spectralFactor, map_add,
    map_smul, map_smul, map_one]
  rfl

include hs in
lemma lifted_conjugation (f : Matrix ι ι ℂ →ₐ[ℂ] Matrix (ι × ι) (ι × ι) ℂ)
    (hf : ∀ A, (f A)ᴴ = f Aᴴ) (u : ℝ) (A : Matrix (Cfg d r) (Cfg d r) ℂ) :
    inverseAction (polynomialRow (f.mapMatrix R.centered) u r) (siteHom (ι × ι) _ A) =
      localConjugate (spectatorGate f hf (R.realGate S hS ha.le ha₀ u)) A :=
  inverseAction_scaled (polynomialRow_unit (extend_quadratic (R.centered_quadratic ha.le) f hf)
    (width_ge_one ha₀ hs) (strip_real u) r)
    (Gate.Ug_unitary _).1 (R.lifted_row S hS ha₀ ha f hf u r) _

lemma realGate_isometry (u : ℝ) :
    ∀ x, ‖(R.realGate S hS ha.le ha₀ u).Trow x‖ = ‖x‖ :=
  norm_eq_of_local _ (Gate.norm_Trow_emb _ (R.realGate_absorption S hS ha.le ha₀ u)
    (half_pos (Casimir.decrease_pos (Casimir.d_one S)
      (positive_width ha₀ s) u)) zero_lt_one)

def inverseExchange (u v : ℂ) := R.stripMatrix ha₀ ha (-(exchangeParam u v)) * swapM

lemma inverseExchange_real (u v : ℝ) :
    R.inverseExchange ha₀ ha u v = (R.spectralExchange ha₀ ha u v)ᴴ := by
  have h₀ := exchangeParam_real u v
  have h : star (exchangeParam u v) = -(exchangeParam u v) := by
    apply Complex.ext <;> simp [h₀]
  rw [inverseExchange, spectralExchange, conjTranspose_mul, swapM_herm,
    R.strip_adjoint ha₀ ha (by simp [h₀]), h]

def localKernel (A B : Matrix (Cfg d r) (Cfg d r) ℂ) (u v : ℂ) :=
  let D := auxHom (ι × ι) (Cfg d r)
  let L := siteHom (ι × ι) (Cfg d r)
  tauA (D (R.inverseExchange ha₀ ha u v) *
    inverseAction (polynomialRow R.pairA u r) (L Aᴴ) *
    D (R.spectralExchange ha₀ ha u v) *
    inverseAction (polynomialRow R.pairB v r) (L B))

include hs in
theorem localKernel_real (p : ℤ) (A B : Matrix (Cfg d r) (Cfg d r) ℂ) (u v : ℝ) :
    R.localKernel ha₀ ha A B u v =
      ⟪(R.realGate S hS ha.le ha₀ u).Trow (emb p r A),
        (R.realGate S hS ha.le ha₀ v).Trow (emb p r B)⟫_ℂ := by
  rw [crossed_inner _ _ _ (R.realGate_isometry S hS ha₀ ha u)
    (R.realGate_isometry S hS ha₀ ha v) (R.spectralExchange_unitary ha₀ ha u v)
    (R.gate_interchange S hS ha₀ ha u v)]
  dsimp only [localPair, localKernel, pairA, pairB]
  rw [localConjugate_adjoint, R.inverseExchange_real ha₀ ha u v, conjTranspose_auxHom,
    R.lifted_conjugation S hS ha₀ ha hs _ conjTranspose_auxHom,
    R.lifted_conjugation S hS ha₀ ha hs _ conjTranspose_siteHom]
  rfl

end RectangleModule

end Kpz.Profile.Scatter
