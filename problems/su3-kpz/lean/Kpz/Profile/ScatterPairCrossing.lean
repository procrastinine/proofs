import Kpz.Profile.ScatterBraidMetric

/-!
# A unitary crossing for two rectangular pairs

A swap restores the order of the registers. The positive square
root of the two internal exchanges turns the invariant metric into
the usual Hilbert space metric.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Kpz.LaxFamily
open scoped MatrixOrder ComplexOrder ComplexConjugate

namespace Kpz.Profile.Scatter

open Braid

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

lemma unitary_of_metric {D A W : Mat ι} (hd : IsUnit D) (hw : W * D = D * A)
    (h : Aᴴ * (Dᴴ * D) * A = Dᴴ * D) : Wᴴ * W = 1 := by
  have hd' : IsUnit Dᴴ := hd.star
  apply hd'.mul_left_cancel
  apply hd.mul_right_cancel
  rw [Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_assoc _ W, hw, ← conjTranspose_mul,
    hw, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Dᴴ, ← Matrix.mul_assoc, h]

lemma paired_metric {A B : Mat ι} (ha : A.PosDef) (hb : B.PosDef) :
    let D := auxHom ι ι (CFC.sqrt A) * siteHom ι ι (CFC.sqrt B)
    Dᴴ * D = auxHom ι ι A * siteHom ι ι B := by
  have ha' : (CFC.sqrt A)ᴴ = CFC.sqrt A := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
  have hb' : (CFC.sqrt B)ᴴ = CFC.sqrt B := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
  dsimp only
  rw [conjTranspose_mul, conjTranspose_auxHom, conjTranspose_siteHom, ha', hb',
    ← aux_site_comm, Matrix.mul_assoc, ← Matrix.mul_assoc (siteHom _ _ _), ← aux_site_comm,
    Matrix.mul_assoc (auxHom _ _ _), ← Matrix.mul_assoc, ← map_mul, ← map_mul,
    CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr ha.posSemidef),
    CFC.sqrt_mul_sqrt_self B (Matrix.nonneg_iff_posSemidef.mpr hb.posSemidef)]

lemma swap_metric (A B : Mat ι) :
    swapMᴴ * (auxHom ι ι A * siteHom ι ι B) * swapM =
      auxHom ι ι B * siteHom ι ι A := by
  rw [swapM_herm, ← Matrix.mul_assoc, register_swap_left, Matrix.mul_assoc (siteHom _ _ A),
    register_swap_right, Matrix.mul_assoc, Matrix.mul_assoc, swapM_mul_swapM,
    Matrix.mul_one, ← aux_site_comm]

namespace RectangleModule

variable {d a s : ℕ} [NeZero d] (R : RectangleModule ι d a s) (ha₀ : 1 ≤ a) (ha : a < d)
  (hs : 1 ≤ s) {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1)

def pairRoot (x : ℝ) := CFC.sqrt (R.stripMatrix ha₀ ha x)

def crossRoot (x y : ℝ) :=
  front ι (R.pairRoot ha₀ ha x) * back ι (R.pairRoot ha₀ ha y)

def crossing (u v x y : ℝ) :=
  Braid.cross (R.move₁ ha₀ ha) (R.move₂ ha₀ ha) (R.move₃ ha₀ ha)
    (upper u x) (lower u x) (upper v y) (lower v y)

def crossingUnitary (u v x y : ℝ) :=
  R.crossRoot ha₀ ha x y * (swapM * R.crossing ha₀ ha u v x y) *
    Ring.inverse (R.crossRoot ha₀ ha x y)

lemma strip_respect : Respect (R.stripMatrix ha₀ ha) := by
  intro z hz
  rw [R.strip_adjoint ha₀ ha hz]
  exact mul_eq_one_comm.mp (R.strip_inverse ha₀ ha (t := star z) (by simpa using hz))

include hs in
lemma braid_left : Law (R.move₁ ha₀ ha) (R.move₂ ha₀ ha) :=
  fun ha' hb hc => braid (width_ge_one ha₀ hs) (R.spin₁_quadratic ha)
    (R.spin₂_quadratic ha) (R.spin₃_quadratic ha) R.four_scalar
    (R.adjacent₁ ha₀ ha) (R.adjacent₂ ha₀ ha) ha' hb hc

include hs in
lemma braid_right : Law (R.move₂ ha₀ ha) (R.move₃ ha₀ ha) :=
  fun ha' hb hc => braid (width_ge_one ha₀ hs) (R.spin₂_quadratic ha)
    (R.spin₃_quadratic ha) (R.spin₄_quadratic ha) R.four_scalar.rotate
    (R.adjacent₂ ha₀ ha).rotate (R.adjacent₃ ha₀ ha) ha' hb hc

include hx in
lemma strip_positive : (R.stripMatrix ha₀ ha x).PosDef := by
  rw [R.stripMatrix_eq ha₀ ha (t := x) hx]
  exact R.exchange_posDef ha₀ ha hx

include hx in
lemma pairRoot_unit : IsUnit (R.pairRoot ha₀ ha x) :=
  sqrt_unit (R.strip_positive ha₀ ha hx)

include hx hy

lemma crossRoot_unit : IsUnit (R.crossRoot ha₀ ha x y) :=
  ((R.pairRoot_unit ha₀ ha hx).map (front ι)).mul ((R.pairRoot_unit ha₀ ha hy).map (back ι))

lemma crossingUnitary_mul (u v : ℝ) :
    R.crossingUnitary ha₀ ha u v x y * R.crossRoot ha₀ ha x y =
      R.crossRoot ha₀ ha x y * (swapM * R.crossing ha₀ ha u v x y) := by
  rw [crossingUnitary, Matrix.mul_assoc, Ring.inverse_mul_cancel _
    (R.crossRoot_unit ha₀ ha hx hy), Matrix.mul_one]

include hs in
theorem crossing_unitary (u v : ℝ) :
    (R.crossingUnitary ha₀ ha u v x y)ᴴ * R.crossingUnitary ha₀ ha u v x y = 1 := by
  apply unitary_of_metric (R.crossRoot_unit ha₀ ha hx hy)
    (R.crossingUnitary_mul ha₀ ha hx hy u v)
  have hr : Respect (R.stripMatrix ha₀ ha) := R.strip_respect ha₀ ha
  have hm := Braid.metric (R.braid_left ha₀ ha hs) (R.braid_right ha₀ ha hs) (R.far_commute ha₀ ha)
    (hr.extend (front ι) conjTranspose_auxHom) (hr.extend (middle ι) middle_adj)
    (hr.extend (back ι) conjTranspose_siteHom) (near hx hy u v)
    (neg_star_upper u x) (neg_star_upper v y)
  rw [upper_lower, upper_lower] at hm
  rw [crossRoot, pairRoot, pairRoot, front, back, paired_metric (R.strip_positive ha₀ ha hx)
    (R.strip_positive ha₀ ha hy), conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ swapM, Matrix.mul_assoc, ← Matrix.mul_assoc swapMᴴ,
    ← Matrix.mul_assoc swapMᴴ, swap_metric, ← Matrix.mul_assoc]
  exact hm

end RectangleModule

end Kpz.Profile.Scatter
