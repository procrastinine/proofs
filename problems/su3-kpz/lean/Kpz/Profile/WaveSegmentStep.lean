import Kpz.Profile.WaveSegmentExponent
import Kpz.Profile.WaveSegmentMap
import Kpz.Profile.WaveSquareRailLimit
import Kpz.Profile.WaveSquareIndependent
import Kpz.Profile.WaveUniformCumulative

/-!
# The logarithm of a diagonal entry along a product of rank-one factors
-/
noncomputable section

open Matrix Real MeasureTheory Filter Kpz.Profile.Scatter
open scoped Topology Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne


open Square Square.Rotation Groups


namespace Rail

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι] {X : Type} [MeasurableSpace X]
  {L : List ι} {i : ι} {U : Rotation.Group n} {A : Operator n} {z : ℂ} {s : ι → RowLabel} {b p t : ℝ}

def growth (U : Rotation.Group n) (j : Fin n) (A : Operator n) : ℝ :=
  diagonalLog ((advance A U).valᴴ * A * U.val) j

omit [NeZero n] in
lemma growth_measurable {F : X → Operator n} (U : Rotation.Group n) (j : Fin n)
    (hf : ∀ a b, Measurable (fun x => F x a b)) :
    Measurable (fun x => growth U j (F x)) := by
  have hg : Measurable (fun x => advance (F x) U) := measurable_advance hf measurable_const
  have ha : Rotation.Coefficients (fun x => (advance (F x) U).val) :=
    Measurable.of_eval fun i => Measurable.of_eval fun k => (measurable_entry i k).comp hg
  have hb : Rotation.Coefficients F := Measurable.of_eval fun i => Measurable.of_eval (hf i)
  exact (((ha.adjoint.mul hb).mul (Rotation.Coefficients.const U.val)).entry j j).norm.log

omit [NeZero n] in
lemma growth_one (U : Rotation.Group n) (j : Fin n) : growth U j 1 = 0 := by
  let R := (advance 1 U).valᴴ * 1 * U.val
  have he : Rᴴ*R = 1 := by
    unfold R
    simp only [Matrix.mul_one,conjTranspose_mul,conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (advance 1 U).val,mul_eq_one_comm.mp (unit _),
      Matrix.one_mul,unit]
  have ht : R.BlockTriangular id := advance_tri (by simp) _
  have hr := upper_inverse ht
  rw [Matrix.inv_eq_left_inv he] at hr
  have hd := upper_diag_mul hr ht j
  rw [he,Matrix.one_apply_eq,conjTranspose_apply] at hd
  have hn := congrArg norm hd
  rw [norm_one,norm_mul,norm_star] at hn
  have hw : ‖R j j‖ = 1 := by nlinarith only [hn,norm_nonneg (R j j)]
  change Real.log ‖R j j‖ = _
  rw [hw,Real.log_one]

omit [NeZero n] in
lemma growth_step (U : Rotation.Group n) (j : Fin n) (hA : A.det ≠ 0)
    {P : Line n} (hP : IsLine P) (z : ℂ) :
    growth U j (patch P.val z * A) =
      growth U j A + increment z.re (advance A U).val j P := by
  let X := patch P.val z
  let V := advance A U
  let W := advance (X*A) U
  have hx : X.det ≠ 0 := patch_det _ _
  have hd := det_mul_ne hA (unit_det (unit U))
  have ht : (W.valᴴ * X * V.val).BlockTriangular id := by
    rw [show W.val = _ from advance_val (det_mul_ne hx hA) U,
      show V.val = _ from advance_val hA U,Matrix.mul_assoc X]
    exact QR.transport_upper (det_mul_ne hx hd)
  have h₁ := det_mul_ne (det_mul_ne (unit_det_adjoint (unit W)) hx) (unit_det (unit V))
  have h₂ := det_mul_ne (det_mul_ne (unit_det_adjoint (unit V)) hA) (unit_det (unit U))
  have he : diagonalLog (W.valᴴ * X * V.val) j = increment z.re V.val j P := by
    obtain ⟨v,hv,he⟩ := hP
    unfold X at ht ⊢
    rw [he] at ht ⊢
    exact diagonalLog_increment (unit _) (unit _) hv ht j he
  change diagonalLog (W.valᴴ * (X*A) * U.val) j = _
  rw [show W.valᴴ * (X*A) * U.val = W.valᴴ * X * V.val * (V.valᴴ * A * U.val) by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V.val,mul_eq_one_comm.mp (unit V),Matrix.one_mul],
    diagonalLog_mul ht h₁ (advance_tri hA U) h₂,he,add_comm]
  rfl

omit [NeZero n] [Fintype ι] in
lemma path_det (x : ι → Line n) (z : ℂ) : (path s b L x z).det ≠ 0 := by
  induction L with
  | nil => simp [path]
  | cons i L ih => exact det_mul_ne (patch_det _ _) ih

omit [NeZero n] [Fintype ι] in
lemma path_local (x y : ι → Line n) (h : ∀ i ∈ L, x i = y i) :
    path s b L x z = path s b L y z := by
  unfold path
  exact congrArg List.prod (List.map_congr_left fun i hi => by rw [h i hi])

end Rail

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
