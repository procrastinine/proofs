import Kpz.ThermalRegister.RootCoordinates

/-!
# The grading of the adjoint module

The cominuscule condition on positive roots forces the cubic
equation for the adjoint action, since the negative roots have
opposite weight and the Cartan generators have weight zero.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent Kpz.CurrentBound
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister.Casimir

variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin n)} {S : Setting N d}
variable {L J : Type} [Fintype L] [Fintype J] {R : RootBasis V L J}
  {ρ ω η : L → ℝ} {x : Fin N → ℝ} {s : ℝ} {X : Matrix (Fin n) Unit ℂ}

lemma ad_hVec (hV : V.cT ≠ 0) (hx : V.act x = R.linearH ω) (a : L) :
    adH G x *ᵥ hVec R a = 0 := by
  rw [hVec,ad_coords hV (R.cartan a),hx,linearH_cartan,map_zero]

lemma ad_eVec (hV : V.cT ≠ 0) (hx : V.act x = R.linearH ω) (j : J) :
    adH G x *ᵥ eVec R j = ((ω ⬝ᵥ R.rootWeight j:ℝ):ℂ) • eVec R j := by
  rw [eVec,ad_coords hV (R.root j),hx,R.linearH_eig,map_smul]
  rfl

lemma ad_fVec (hV : V.cT ≠ 0) (hx : V.act x = R.linearH ω) (j : J) :
    adH G x *ᵥ fVec R j = -((ω ⬝ᵥ R.rootWeight j:ℝ):ℂ) • fVec R j := by
  have hm : R.F j ∈ lieImage V := lieImage_star (R.root j)
  rw [fVec,ad_coords hV hm,hx,linearH_lower,map_smul]
  rfl

theorem grade_cubic (hV : V.cT ≠ 0) (hx : V.act x = R.linearH ω)
    (hc : ∀ j, ω ⬝ᵥ R.rootWeight j = 0 ∨ ω ⬝ᵥ R.rootWeight j = 1) :
    adH G x * adH G x * adH G x = adH G x := by
  let W := adH G x
  have hh (a : L) : (W*W*W) *ᵥ hVec R a = W *ᵥ hVec R a := by
    simp only [W,← mulVec_mulVec,ad_hVec hV hx,mulVec_zero]
  have he (j : J) : (W*W*W) *ᵥ eVec R j = W *ᵥ eVec R j := by
    rcases hc j with hj|hj <;>
      simp [W,← mulVec_mulVec,ad_eVec hV hx,hj]
  have hf (j : J) : (W*W*W) *ᵥ fVec R j = W *ᵥ fVec R j := by
    rcases hc j with hj|hj <;>
      simp [W,← mulVec_mulVec,ad_fVec hV hx,hj,mulVec_neg]
  change W*W*W = W
  refine Matrix.ext_iff_mulVec.2 fun v => ?_
  rw [coords_expansion R hV v]
  simp only [mulVec_add,mulVec_sum,mulVec_smul,hh,he,hf]

end Kpz.ThermalRegister.Casimir
