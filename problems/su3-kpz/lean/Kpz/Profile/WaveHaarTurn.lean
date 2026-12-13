import Kpz.Profile.WaveHaarZeros

/-!
# The exchange at two coincident labels
-/

noncomputable section

open Matrix MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator Topology

namespace Kpz.Profile.Scatter

variable {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]

def transverse (P Q : Plane d) : ℂ := (P.val+Q.val-1).det

omit [Nonempty d] in
lemma continuous_transverse : Continuous (Function.uncurry (transverse (d:=d))) := by
  exact ((continuous_fst.subtype_val.add continuous_snd.subtype_val).sub
    continuous_const).matrix_det

omit [Nonempty d] in
lemma transverse_self (Q : Plane d) : transverse Q Q ≠ 0 := by
  let B := Q.val+Q.val-1
  have h : B * B = 1 := by
    unfold B
    simp only [sub_mul,add_mul,mul_sub,mul_add,Q.property.isIdempotentElem.eq,
      one_mul,mul_one]
    abel
  have hh : B.det * B.det = 1 := by rw [← det_mul,h,det_one]
  exact left_ne_zero_of_mul (hh.trans_ne one_ne_zero)

theorem transverse_ae (P : Plane d) :
    ∀ᵐ z ∂(orbitLaw P).prod (orbitLaw P), transverse z.1 z.2 ≠ 0 := by
  refine (Measure.ae_prod_iff_ae_ae (isOpen_ne_fun
    (continuous_transverse (d:=d)) continuous_const).measurableSet).mpr ?_
  filter_upwards [orbitLaw_supported P] with Q hq
  refine orbit_analytic_nonzero P (transverse Q)
    (continuous_transverse.comp (continuous_const.prodMk continuous_id)) ?_ hq (transverse_self Q)
  intro u T t _
  exact det_analytic (((analyticAt_const (v:=Q.val)).add
    (rotation_analytic u T t)).sub (analyticAt_const (v:=1)))

omit [Nonempty d] in
theorem turn_equal (a : RowLabel) (P Q : Plane d) (ht : transverse P Q ≠ 0) :
    IsUnit (turn a a P.val Q.val) ∧ (exchange a a P.val Q.val).1 = Q.val := by
  let c : ℂ := Complex.I * a.r
  have hc : IsUnit c := isUnit_iff_ne_zero.mpr
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr a.positive.ne'))
  have he : turn a a P.val Q.val = c • (P.val+Q.val-1) := by
    unfold turn RowLabel.skew c
    module
  have hi : IsUnit (turn a a P.val Q.val) := by
    rw [he,Matrix.isUnit_iff_isUnit_det,Matrix.det_smul]
    exact (hc.pow _).mul (isUnit_iff_ne_zero.mpr ht)
  refine ⟨hi,?_⟩
  apply hi.mul_right_cancel
  change turn a a P.val Q.val * P.val * (turn a a P.val Q.val)⁻¹ * _ = _
  rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hi),
    Matrix.mul_one,he,Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.add_mul,Matrix.mul_add,P.property.isIdempotentElem.eq,Q.property.isIdempotentElem.eq,
    Matrix.one_mul,Matrix.mul_one]
  abel_nf


variable {ι : Type*} {l : Filter ι} {a : ι → RowLabel} {b : RowLabel}

omit [Nonempty d] in
theorem exchange_limit {P Q : Plane d} (ht : transverse P Q ≠ 0)
    (hv : Tendsto (fun i => (a i).v) l (𝓝 b.v))
    (hr : Tendsto (fun i => (a i).r) l (𝓝 b.r)) :
    Tendsto (fun i => (exchange (a i) b P.val Q.val).1) l (𝓝 Q.val) := by
  let T := turn b b P.val Q.val
  have hT : Tendsto (fun i => turn (a i) b P.val Q.val) l (𝓝 T) :=
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hv).sub_const _).smul_const _ |>.add
      ((((Complex.continuous_ofReal.continuousAt.tendsto.comp hr).const_mul _).smul_const _).add_const _)
  obtain ⟨hi,he⟩ := turn_equal b P Q ht
  have hm : ContinuousAt Ring.inverse T.det := by
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext fun _ => Ring.inverse_eq_inv _]
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det T).mp hi).ne_zero
  have hu := (continuousAt_matrix_inv T hm).tendsto.comp hT
  have hh : Tendsto (fun i => (exchange (a i) b P.val Q.val).1) l
      (𝓝 (exchange b b P.val Q.val).1) := (hT.mul_const P.val).mul hu
  rwa [he] at hh

end Kpz.Profile.Scatter
