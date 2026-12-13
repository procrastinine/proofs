import Kpz.Profile.ScatterGaugeSeparate

/-!
# Two-sided mixed contact estimate in all rectangular representations

We average over a complete orthogonal colour basis. Each squared
commutator is then a product of the two trace coefficients and the
adjoint Casimir. This gives the leading term with its exact constant,
uniformly in both rectangle heights.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows.Gate Kpz.LaxFamily Kpz.Setting
open scoped Kronecker ComplexConjugate InnerProductSpace

namespace Kpz.Profile.Cut.Contact
open Scatter RectangleModule Optical

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {n d a b s t : ℕ} [NeZero d]
  {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  (R : RectangleModule ι d a s) (W : RectangleModule κ d b t)
  (ha : a ≤ d) (hb : b ≤ d)
  {u v : ℝ} {V : unitaryGroup (ι × κ) ℂ}

include hS ha hb in
lemma commutator_size :
    let X := flatten ((auxHom ι κ).mapMatrix R.centered)
    let Y := flatten ((siteHom ι κ).mapMatrix W.centered)
    normalizedHS (X*Y-Y*X)^2 = 8*S.V.cT*(n*S.V.cT*rowVariance d a s*rowVariance d b t) := by
  dsimp only
  rw [spin_flatten R hS ha,spin_flatten W hS hb,norm_spin_commutator_mixed,
    ←ratio_aux R hS ha,←ratio_aux W hS hb]
  have hx : 2*S.𝔤.Cadj*S.V.cT = 1 := by
    have h : (2:ℝ)^2*S.V.cT*S.𝔤.Cadj/2 = 1 := fixedData_kappa R hS ha
    linarith
  linear_combination -16*(R.aux S hS ha).cT*(W.aux S hS hb).cT*n*S.𝔤.Cadj*S.V.cT*hx

def aggregate (S : Kpz.LaxFamily.Setting n d) (R : RectangleModule ι d a s)
    (V : unitaryGroup (ι × κ) ℂ) := ∑ i, changes R V (S.V.T i)

lemma aggregate_nonneg : 0 ≤ aggregate S R V :=
  Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by norm_num)

include hS ha in
lemma displacement_size :
    let X := flatten ((auxHom ι κ).mapMatrix R.centered)
    let D := auxHom (ι × κ) (Fin d) V.val
    normalizedHS (Dᴴ*X*D-X)^2 = 8*S.V.cT*aggregate S R V := by
  dsimp only
  have hu : V.valᴴ*V.val=1 := UnitaryGroup.star_mul_self V
  rw [spin_flatten R hS ha,aux_spin_conjugate hu,spin_difference]
  unfold aggregate changes
  rw [←Finset.sum_div]
  change 4*(S.V.cT * ∑ i, normalizedHS (V.valᴴ * auxHom ι κ (R.action (S.V.T i)) *
      V.val - auxHom ι κ (R.action (S.V.T i)))^2) = _
  ring

include hS in
theorem aggregate_radius (he : (R.evaluation ha).Exchanges (W.evaluation hb) u v V) :
    |(n*S.V.cT*rowVariance d a s*rowVariance d b t) -
      (halfWidth a s^2+halfWidth b t^2+(u-v)^2)*aggregate S R V| ≤
       2*halfWidth a s*halfWidth b t*aggregate S R V := by
  let X := (auxHom ι κ).mapMatrix R.centered
  let Y := (siteHom ι κ).mapMatrix W.centered
  let D := auxHom (ι × κ) (Fin d) V.val
  have hu : V.valᴴ*V.val=1 := UnitaryGroup.star_mul_self V
  have hd : Dᴴ * D = 1 := by
    unfold D
    rw [conjTranspose_auxHom,←map_mul,hu,map_one]
  have hx : TwoPoint X (halfWidth a s) :=
    extend_quadratic (R.centered_quadratic ha) (auxHom ι κ) conjTranspose_auxHom
  have hy : TwoPoint Y (halfWidth b t) :=
    extend_quadratic (W.centered_quadratic hb) (siteHom ι κ) conjTranspose_siteHom
  have h := (exchange_flatten (X := X) (Y := Y) he.2).radius hd
    (by rw [flatten_adjoint,twoPoint_adjoint hx]) (by rw [flatten_adjoint,twoPoint_adjoint hy])
    (by rw [←map_mul,hx.square,map_smul,map_one])
    (by rw [←map_mul,hy.square,map_smul,map_one])
    (by unfold halfWidth;positivity) (by unfold halfWidth;positivity)
  unfold X Y at h
  rw [commutator_size hS R W ha hb,displacement_size hS R ha] at h
  have hp : 0 < 8*S.V.cT := mul_pos (by norm_num) S.cV_pos
  apply le_of_mul_le_mul_left _ hp
  rw [show 8*S.V.cT*|n*S.V.cT*rowVariance d a s*rowVariance d b t -
      (halfWidth a s^2+halfWidth b t^2+(u-v)^2)*aggregate S R V| =
      |8*S.V.cT*(n*S.V.cT*rowVariance d a s*rowVariance d b t -
      (halfWidth a s^2+halfWidth b t^2+(u-v)^2)*aggregate S R V)| by
        rw [abs_mul,abs_of_pos hp],mul_sub,mul_left_comm (8*S.V.cT)
    (_+_),mul_left_comm (8*S.V.cT) (2*halfWidth a s*halfWidth b t)]
  exact h

end Kpz.Profile.Cut.Contact
