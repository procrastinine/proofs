import Kpz.Profile.WaveUniformCorners
import Kpz.Profile.WaveUniformInvariant
import Kpz.Profile.WaveSquareHaar
import Kpz.Profile.CoherentOrbit

/-!
# A line under Haar rotations

The mean of the overlap with any fixed line is exactly 1/n.
For lines at different sites this removes every off-diagonal
term from the incoming current variance.
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {n : ℕ} [NeZero n]

def basePlane (n : ℕ) [NeZero n] : Plane (Fin n) :=
  let E := frame (NeZero.one_le : 1 ≤ n)
  ⟨E * Eᴴ, by
    have he : Eᴴ * E = 1 := frame_iso _
    constructor
    · show E * Eᴴ * (E * Eᴴ) = E * Eᴴ
      rw [← Matrix.mul_assoc,Matrix.mul_assoc E Eᴴ E,he,Matrix.mul_one]
    · change (E * Eᴴ)ᴴ = E * Eᴴ
      rw [conjTranspose_mul,conjTranspose_conjTranspose]⟩

def lineLaw (n : ℕ) [NeZero n] := orbitLaw (basePlane n)

instance lineLaw_probability : IsProbabilityMeasure (lineLaw n) := orbitLaw_prob _

lemma rotation_column (U : unitaryGroup (Fin n) ℂ) :
    U.val * frame (NeZero.one_le : 1 ≤ n) = rayOf (U.val.col 0) := by
  ext i j : 1
  rw [Matrix.mul_apply]
  simp only [frame,submatrix_apply,id_eq,Matrix.one_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,rayOf,replicateCol_apply,col_apply]
  rw [Subsingleton.elim j 0]
  rfl

lemma rotation_unit (U : unitaryGroup (Fin n) ℂ) :
    (rayOf (U.val.col 0))ᴴ * rayOf (U.val.col 0) = 1 := by
  rw [← rotation_column]
  exact product_isometry (UnitaryGroup.star_mul_self U) (frame_iso _)

lemma rotation_line (U : unitaryGroup (Fin n) ℂ) :
    (orbitMap (basePlane n) U).val = rayOf (U.val.col 0) * (rayOf (U.val.col 0))ᴴ := by
  rw [← rotation_column,conjTranspose_mul]
  change U.val * (frame _ * (frame _)ᴴ) * U.valᴴ = _
  simp only [Matrix.mul_assoc]

lemma lineLaw_line : ∀ᵐ P ∂lineLaw n, IsLine P := by
  filter_upwards [orbitLaw_supported (basePlane n)] with P hP
  obtain ⟨U,rfl⟩ := hP
  exact ⟨_,rotation_unit U,rotation_line U⟩

def centeredPlane (P : Plane (Fin n)) := P.val - (n:ℂ)⁻¹ • (1 : SquareMatrix n)

def overlap (P Q : Plane (Fin n)) := (trace (centeredPlane P * centeredPlane Q)).re

omit [NeZero n] in
lemma overlap_continuous : Continuous (Function.uncurry (overlap (n := n))) := by
  unfold Function.uncurry overlap centeredPlane
  fun_prop

lemma first_column :
    Square.UnitaryLaw (normalizedRotations (Fin n))
      (fun U => U.val.col 0) :=
  Square.Rotation.column_of_left (D := n) (normalizedRotations (Fin n)) (0 : Fin n)

lemma first_mass {v : Ray n} (hv : vᴴ * v = 1) :
    (∫ U, mass (rayOf (U.val.col 0)) v - (n:ℝ)⁻¹ ∂normalizedRotations (Fin n)) = 0 := by
  have hf := FrameLaw.of_unitary (first_column (n := n))
  have hb := hf 1 zero_lt_one v hv
  have hi : Integrable (fun U => mass (rayOf (U.val.col 0)) v)
      (normalizedRotations (Fin n)) := by
    simpa only [pow_one] using! (hb.moment 1).1
  rw [integral_sub hi (integrable_const _),(hf.moments hv).1,integral_const,probReal_univ,
      one_smul,Nat.cast_one,one_div,sub_self]

lemma overlap_rotation {v : Ray n} (hv : vᴴ * v = 1) {P : Plane (Fin n)}
    (he : P.val = v * vᴴ) (U : unitaryGroup (Fin n) ℂ) :
    overlap P (orbitMap (basePlane n) U) = mass (rayOf (U.val.col 0)) v - (n:ℝ)⁻¹ := by
  rw [overlap,trace_mul_comm,centeredPlane,centeredPlane,he,rotation_line]
  change (trace (centered (rayOf (U.val.col 0)) * centered v)).re = _
  rw [centered_pair (NeZero.pos n) (rotation_unit U) hv,Complex.ofReal_re]

omit [NeZero n] in
lemma overlap_left (P : Plane (Fin n)) : Measurable (overlap P) := by
  have hc : Continuous (fun Q : Plane (Fin n) => (P,Q)) := continuous_const.prodMk continuous_id
  exact ((overlap_continuous (n := n)).comp hc).measurable

lemma rotation_integral (f : Plane (Fin n) → ℝ) (hf : Measurable f) :
    (∫ Q, f Q ∂lineLaw n) =
      ∫ U, f (orbitMap (basePlane n) U) ∂normalizedRotations (Fin n) :=
  integral_map (f := f) (μ := normalizedRotations (Fin n))
    (orbitMap_continuous (basePlane n)).aemeasurable hf.aestronglyMeasurable

lemma overlap_mean {P : Plane (Fin n)} (hp : IsLine P) :
    (∫ Q, overlap P Q ∂lineLaw n) = 0 := by
  obtain ⟨v,hv,he⟩ := hp
  refine (rotation_integral (overlap P) (overlap_left P)).trans ?_
  simp_rw [overlap_rotation (P := P) hv he]
  exact first_mass hv

lemma overlap_self {P : Plane (Fin n)} (hp : IsLine P) :
    overlap P P = 1 - (n:ℝ)⁻¹ := by
  obtain ⟨v,hv,he⟩ := hp
  rw [overlap,centeredPlane,he]
  change (trace (centered v * centered v)).re = _
  rw [centered_pair (NeZero.pos n) hv hv,Complex.ofReal_re,mass,hv,Fin.sum_univ_one,
    Matrix.one_apply_eq,norm_one,one_pow]

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
