module

public import Kpz.Profile.WavePhaseBound

/-!
# Uniform bounds on a separated spectral domain

Separation from the spectral parameter and its reflection controls
both factors of the conjugating matrix, including their inverses.
The bound on the two residues then controls the change of any observable.
-/

@[expose] public section

noncomputable section

open Filter
open scoped ComplexConjugate Topology

namespace Kpz.Profile.PhaseWord

/-- The same constant bounds the height and both reciprocal distances. -/
structure Separated (w v : ℂ) (M : ℝ) : Prop where
  one : 1 ≤ M
  high : ‖height w‖ ≤ M
  gap : 1 ≤ M * ‖v-w‖
  reflected : 1 ≤ M * ‖v-conj w‖

variable {M : ℝ} {w z v : ℂ}

lemma Separated.pos (h : Separated w v M) : 0 < M := zero_lt_one.trans_le h.one

lemma Separated.ne (h : Separated w v M) : v ≠ w := by
  rintro rfl
  have hh := h.gap
  norm_num at hh

lemma Separated.ne_conj (h : Separated w v M) : v ≠ conj w := by
  rintro rfl
  have hh := h.reflected
  norm_num at hh

lemma Separated.le (h : Separated w v M) : ‖(v-w)⁻¹‖ ≤ M := by
  rw [norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h.ne))]
  exact h.gap

lemma Separated.le_conj (h : Separated w v M) : ‖(v-conj w)⁻¹‖ ≤ M := by
  rw [norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h.ne_conj))]
  exact h.reflected

lemma Separated.mono (h : Separated w v M) {N : ℝ} (he : M ≤ N) : Separated w v N :=
  ⟨h.one.trans he, h.high.trans he,
    h.gap.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)),
    h.reflected.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩

private lemma smaller_gap (hp : 0 < M) (h : 1 ≤ M*‖v-w‖)
    (he : 2*M*‖z-w‖ ≤ 1) : 1 ≤ 2*M*‖v-z‖ := by
  have hv : ‖v-w‖ ≤ ‖v-z‖ + ‖z-w‖ := by
    simpa only [dist_eq_norm] using dist_triangle v z w
  linarith only [h,he,mul_le_mul_of_nonneg_left hv hp.le]

theorem Separated.nearby (h : Separated w v M) (hn : Nearby w z)
    (he : 2*M*‖z-w‖ ≤ 1) : Separated z v (2*M) := by
  refine ⟨h.one.trans (by linarith only [h.pos]), ?_, smaller_gap h.pos h.gap he,
    smaller_gap h.pos h.reflected ?_⟩
  · have h₀ := h.high
    rw [height_norm hn.start] at h₀
    rw [height_norm hn.finish]
    linarith only [h₀, hn.bounds.2, hn.start]
  · rwa [← map_sub, Complex.norm_conj]

variable {F : Type*} [NormedRing F] [NormedAlgebra ℂ F] [StarRing F] [CStarRing F]
  [NormOneClass F] {E Q : F} {c : ℝ}

omit [NormOneClass F] in
private lemma coefficient_bound (he : IsStarProjection E) {a b : ℂ}
    (ha : ‖a‖ ≤ M) (hb : ‖b⁻¹‖ ≤ M) : ‖(a/b) • E‖ ≤ M^2 := by
  rw [norm_smul,div_eq_mul_inv,norm_mul,sq]
  have hp := (norm_nonneg _).trans ha
  exact (mul_le_of_le_one_right (by positivity) (he.norm_le _)).trans
    (mul_le_mul ha hb (norm_nonneg _) hp)

lemma Separated.forward_bound (h : Separated w v M) (he : IsStarProjection E) :
    ‖forward w v E‖ ≤ 1 + M^2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  exact add_le_add le_rfl (coefficient_bound he h.high h.le_conj)

lemma Separated.reverse_bound (h : Separated w v M) (he : IsStarProjection E) :
    ‖reverse w v E‖ ≤ 1 + M^2 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_one]
  exact add_le_add le_rfl (coefficient_bound he h.high h.le)

def factorBound (M : ℝ) := (1+M^2)^2

lemma factorBound_one (M : ℝ) : 1 ≤ factorBound M :=
  one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _))

variable [StarModule ℂ F]

omit [CStarRing F] [NormOneClass F] in
theorem LinePair.image_projection (h : LinePair E Q c) (hn : Nearby w z) :
    IsStarProjection (imageLine w z (c:ℂ) E Q) :=
  ⟨image_idempotent h.left.isSelfAdjoint h.left.isIdempotentElem
      h.right.isIdempotentElem h.first h.second (hn.nonzero h.pos),
    image_self h.left.isSelfAdjoint h.right.isSelfAdjoint h.first (Complex.conj_ofReal _)⟩

omit [CStarRing F] [NormOneClass F] in
theorem LinePair.inverse (h : LinePair E Q c) (hn : Nearby w z)
    (hw : Separated w v M) (hz : Separated z v M) :
    IsUnit (conjugator w z (c:ℂ) v E Q) ∧
    Ring.inverse (conjugator w z (c:ℂ) v E Q) =
      reverse z v E * forward w v (imageLine w z (c:ℂ) E Q) := by
  let T := imageLine w z (c:ℂ) E Q
  let D := conjugator w z (c:ℂ) v E Q
  let J := reverse z v E * forward w v T
  have hp := factor_inverse (P := T) (h.image_projection hn).isIdempotentElem hw.ne hw.ne_conj
  have he := factor_inverse (P := E) h.left.isIdempotentElem hz.ne hz.ne_conj
  have h1 : D*J = 1 := by
    change (reverse w v T * forward z v E) * (reverse z v E * forward w v T) = 1
    rw [← mul_assoc,mul_assoc _ (forward z _ _),he.1,mul_one,hp.2]
  have h2 : J*D = 1 := by
    change (reverse z v E * forward w v T) * (reverse w v T * forward z v E) = 1
    rw [← mul_assoc,mul_assoc _ (forward w _ _),hp.1,mul_one,he.2]
  have hu : IsUnit D := ⟨⟨D,J,h1,h2⟩,rfl⟩
  refine ⟨hu, show Ring.inverse D = J from ?_⟩
  calc
    _ = Ring.inverse D * (D*J) := by rw [h1, mul_one]
    _ = J := by rw [← mul_assoc,Ring.inverse_mul_cancel _ hu,one_mul]

theorem LinePair.conjugator_bound (h : LinePair E Q c) (hn : Nearby w z)
    (hw : Separated w v M) (hz : Separated z v M) :
    ‖conjugator w z (c:ℂ) v E Q‖ ≤ factorBound M ∧
    ‖Ring.inverse (conjugator w z (c:ℂ) v E Q)‖ ≤ factorBound M := by
  rw [(h.inverse hn hw hz).2, factorBound, sq]
  constructor
  · exact (norm_mul_le _ _).trans (mul_le_mul (hw.reverse_bound (h.image_projection hn))
      (hz.forward_bound h.left) (norm_nonneg _) (by positivity))
  · exact (norm_mul_le _ _).trans (mul_le_mul (hz.reverse_bound h.left)
      (hw.forward_bound (h.image_projection hn)) (norm_nonneg _) (by positivity))

theorem LinePair.conjugate_bound (h : LinePair E Q c) (hn : Nearby w z)
    (hw : Separated w v M) (hz : Separated z v M) (R : F) :
    ‖conjugate (conjugator w z (c:ℂ) v E Q) R‖ ≤ factorBound M ^ 2 * ‖R‖ := by
  obtain ⟨ha,hb⟩ := h.conjugator_bound hn hw hz
  have hp := zero_le_one.trans (factorBound_one M)
  rw [conjugate, show factorBound M^2 * ‖R‖ = factorBound M * ‖R‖ * factorBound M by ring]
  exact (norm_mul_le _ _).trans (mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))) hb
    (norm_nonneg _) (by positivity))

theorem LinePair.quotient_bound (h : LinePair E Q c) (hn : Nearby w z)
    (hw : Separated w v M) (hz : Separated z v M) (R : F) {s : ℂ} {t : ℝ}
    (ht : t ≠ 0) (hv : z = point w s t) :
    ‖quotient t (conjugator w z (c:ℂ) v E Q) R‖ ≤
      8 * M * factorBound M * ‖s‖ * cost c * ‖R‖ := by
  let D := conjugator w z (c:ℂ) v E Q
  have hu := (h.inverse hn hw hz).1
  let B := (t:ℂ)⁻¹ • (D-1)
  have hb : ‖B‖ ≤ 4 * M * ‖s‖ * cost c := by
    unfold B D
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (h.distance hn hw.ne hz.ne_conj hw.pos.le hw.le hz.le_conj)
      (by positivity)).trans_eq ?_
    rw [hv,point,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hp := abs_pos.mpr ht
    field_simp
  have he : ‖B*R-R*B‖ ≤ 2 * (4 * M * ‖s‖ * cost c) * ‖R‖ := by
    have hi := mul_le_mul_of_nonneg_right hb (norm_nonneg R)
    linarith only [norm_sub_le (B*R) (R*B), norm_mul_le B R, norm_mul_le R B, hi]
  have hd := (h.conjugator_bound hn hw hz).2
  rw [quotient_eq hu,norm_smul,norm_neg,Complex.norm_I,one_mul]
  refine (norm_mul_le _ _).trans ((mul_le_mul he hd (norm_nonneg _) ?_).trans_eq (by ring))
  have hp := hw.pos
  have hc := h.pos
  unfold cost
  positivity

end Kpz.Profile.PhaseWord
