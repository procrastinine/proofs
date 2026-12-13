import Kpz.Profile.WavePhaseDistance
import Kpz.Profile.ScatterClassical

/-!
# Two lines at arbitrary widths and rapidities

The turn matrix acts by a scalar multiple of an isometry on the
incoming line. Its component on the other line determines the exact
overlap of the output. This calculation also controls the limit of
the exchange when two labels approach each other.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.PhaseWord

variable {d : ℕ} [NeZero d] {P Q : Plane (Fin d)}

def lineGap (a b : RowLabel) := (a.v-b.v)^2+(a.r-b.r)^2/4

private def amplitude (x r : ℝ) : ℂ := x+Complex.I*r/2

private lemma amplitude_sq (x r : ℝ) :
    amplitude x r * conj (amplitude x r) = ((x^2+r^2/4:ℝ):ℂ) := by
  rw [Complex.mul_conj,Complex.normSq_apply]
  simp [amplitude]
  ring

omit [NeZero d] in
private lemma turn_line (a b : RowLabel) (P Q : Plane (Fin d)) :
    turn a b P.val Q.val * P.val =
      amplitude (a.v-b.v) (a.r-b.r) • P.val +
        (Complex.I*b.r) • (Q.val*P.val) := by
  unfold turn RowLabel.skew amplitude
  simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,
    P.property.isIdempotentElem.eq,Complex.ofReal_sub]
  module

private lemma turn_line_gram (a b : RowLabel) (hP : P ∈ orbit (firstLine d))
    (hQ : Q ∈ orbit (firstLine d)) :
    (turn a b P.val Q.val)ᴴ * (turn a b P.val Q.val * P.val) =
      ((lineGap a b + a.r*b.r*overlap P Q:ℝ):ℂ) • P.val := by
  let A := amplitude (a.v-b.v) (a.r-b.r)
  let T := turn a b P.val Q.val
  have ha : Tᴴ * P.val = conj A • P.val + (-Complex.I*b.r) • (Q.val*P.val) := by
    unfold T turn A amplitude
    rw [conjTranspose_add,conjTranspose_add,a.skew_adjoint P.property,b.skew_adjoint Q.property]
    simp only [conjTranspose_smul,conjTranspose_one,Complex.star_def,
      RowLabel.skew,Matrix.add_mul,Matrix.sub_mul,Matrix.neg_mul,Matrix.smul_mul,Matrix.one_mul,
      P.property.isIdempotentElem.eq,Complex.ofReal_sub,map_add,map_sub,map_mul,map_div₀,
      Complex.conj_ofReal,Complex.conj_I,map_ofNat]
    module
  have hb : Tᴴ * (Q.val * P.val) =
      A • (Q.val*P.val) + (-Complex.I*a.r*overlap P Q) • P.val := by
    unfold T turn A amplitude
    rw [conjTranspose_add,conjTranspose_add,a.skew_adjoint P.property,b.skew_adjoint Q.property]
    simp only [conjTranspose_smul,conjTranspose_one,Complex.star_def,RowLabel.skew,
      Matrix.add_mul,Matrix.sub_mul,Matrix.neg_mul,Matrix.smul_mul,Matrix.one_mul,
      ← Matrix.mul_assoc,Q.property.isIdempotentElem.eq,line_compression hP,
      ← overlap_eq hP hQ,Complex.ofReal_sub,map_sub,Complex.conj_ofReal]
    module
  rw [turn_line,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul]
  change A • (Tᴴ * P.val) + _ • (Tᴴ * (Q.val * P.val)) = _
  rw [ha,hb,smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul]
  have h₁ : A * conj A = (lineGap a b : ℂ) := amplitude_sq _ _
  have h₂ : (Complex.I*b.r)*(-Complex.I*a.r*overlap P Q) =
      ((a.r*b.r*overlap P Q:ℝ):ℂ) := by
    push_cast
    linear_combination -(a.r:ℂ)*b.r*overlap P Q*Complex.I_sq
  rw [h₁,h₂,Complex.ofReal_add]
  module

lemma turn_line_output (a b : RowLabel) (hne : a.v ≠ b.v)
    (hP : P ∈ orbit (firstLine d)) (hQ : Q ∈ orbit (firstLine d)) :
    let T := turn a b P.val Q.val
    ((lineGap a b + a.r*b.r*overlap P Q:ℝ):ℂ) • (exchangePair a b hne (P,Q)).1.val =
      (T*P.val)*(T*P.val)ᴴ := by
  intro T
  have hu : IsUnit T := turn_isUnit a b hne P.property Q.property
  apply hu.mul_right_cancel
  change (_ • (T*P.val*T⁻¹)) * T = _
  rw [Matrix.smul_mul,Matrix.mul_assoc (T*P.val),
    Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det T).mp hu),Matrix.mul_one,
    conjTranspose_mul,show P.valᴴ = P.val from P.property.isSelfAdjoint]
  have he : P.val*(Tᴴ*T) = ((lineGap a b + a.r*b.r*overlap P Q:ℝ):ℂ) • P.val := by
    have h := congrArg Matrix.conjTranspose (turn_line_gram a b hP hQ)
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      show P.valᴴ = P.val from P.property.isSelfAdjoint,conjTranspose_smul,
      Complex.star_def,Complex.conj_ofReal,show P.valᴴ = P.val from P.property.isSelfAdjoint,
      Matrix.mul_assoc] at h
    exact h
  rw [Matrix.mul_assoc (T*P.val),Matrix.mul_assoc P.val,he,Matrix.mul_smul,Matrix.mul_assoc,
    P.property.isIdempotentElem.eq]

lemma firstLine_block (d : ℕ) [NeZero d] : firstLine d = firstBlock d 1 := by
  apply Subtype.ext
  ext i j
  have hi : i.val < 1 ↔ i = 0 := by rw [← Fin.val_inj]; simp
  simp only [firstLine,line,Kpz.Lax.Pz,vecMulVec_apply,Pi.star_apply,
    Pi.single_apply,firstBlock,diagonal_apply,hi]
  split_ifs <;> simp_all

lemma output_line (a b : RowLabel) (hne : a.v ≠ b.v)
    (hP : P ∈ orbit (firstLine d)) (Q : Plane (Fin d)) :
    (exchangePair a b hne (P,Q)).1 ∈ orbit (firstLine d) := by
  obtain ⟨u,hu⟩ := hP
  obtain ⟨V,hV,h⟩ := exchange_orbit a b hne P.property Q.property
  let v : unitaryGroup (Fin d) ℂ := ⟨V,Matrix.mem_unitaryGroup_iff'.mpr hV⟩
  refine ⟨v*u,?_⟩
  rw [orbitMap,rotatePlane_mul,show rotatePlane u (firstLine d) = P from hu]
  exact Subtype.ext (congrArg Prod.fst h).symm

theorem line_overlap (a b : RowLabel) (hne : a.v ≠ b.v)
    (hP : P ∈ orbit (firstLine d)) (hQ : Q ∈ orbit (firstLine d)) :
    1-overlap (exchangePair a b hne (P,Q)).1 Q =
      (1-overlap P Q)*lineGap a b / (lineGap a b + a.r*b.r*overlap P Q) := by
  let T := turn a b P.val Q.val
  let A := amplitude (a.v-b.v) (a.r+b.r)
  let U := (exchangePair a b hne (P,Q)).1
  let c := lineGap a b + a.r*b.r*overlap P Q
  have hc : 0 < c := by
    have ha := a.positive
    have hb := b.positive
    have hθ := overlap_nonneg hP hQ
    have hx := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    unfold c lineGap
    positivity
  have ht : Q.val * (T * P.val) = A • (Q.val * P.val) := by
    unfold T A
    rw [turn_line,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,
      ← Matrix.mul_assoc Q.val Q.val,Q.property.isIdempotentElem.eq]
    simp only [amplitude,Complex.ofReal_add,Complex.ofReal_sub]
    module
  have he : (c:ℂ) • (Q.val*U.val*Q.val) =
      (A * conj A) • (Q.val*P.val*Q.val) := by
    have hx : (c:ℂ) • U.val = (T*P.val)*(T*P.val)ᴴ := turn_line_output a b hne hP hQ
    calc
      _ = (Q.val*(T*P.val))*(Q.val*(T*P.val))ᴴ := by
        rw [← Matrix.smul_mul,← Matrix.mul_smul,hx,conjTranspose_mul Q.val,
          show Q.valᴴ = Q.val from Q.property.isSelfAdjoint]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [ht,conjTranspose_smul,Complex.star_def,conjTranspose_mul,
          show Q.valᴴ = Q.val from Q.property.isSelfAdjoint,
          show P.valᴴ = P.val from P.property.isSelfAdjoint,
          Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Matrix.mul_assoc,
          Matrix.mul_assoc Q.val P.val P.val,P.property.isIdempotentElem.eq]
  have hh := congrArg Matrix.trace he
  unfold A at hh
  rw [trace_smul,trace_smul,amplitude_sq,smul_eq_mul,smul_eq_mul,
    trace_mul_comm (_ * _) Q.val,trace_mul_comm (Q.val*P.val) Q.val,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,Q.property.isIdempotentElem.eq,
    trace_mul_comm Q.val U.val,trace_mul_comm Q.val P.val] at hh
  have hh' := congrArg Complex.re hh
  rw [Complex.re_ofReal_mul,Complex.re_ofReal_mul] at hh'
  change c*overlap U Q = _ * overlap P Q at hh'
  change 1-overlap U Q = _ / c
  rw [eq_div_iff hc.ne']
  unfold c lineGap at *
  linarith only [hh']

end Kpz.Headline.Static
