import Kpz.Profile.ScatterMiddleHS
import Kpz.Profile.ScatterWardUnequal

/-!
# Separation of the large and small rectangular factors

At zero rapidity of the larger register the commutator of their product
with a spin-invariant operator factors through `X + Y - i v`. Left or
right multiplication by this shifted sum is bounded below by half of the
large radius whenever the smaller radius is at most half as large.
-/
noncomputable section

open Matrix Finset Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Braid

namespace Kpz.ModeExclusion.Quantum

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {X Y : Mat ι} {r b v : ℝ}

/-- A Hermitian register factor with the usual quadratic identity. -/
structure Radius (X : Mat ι) (r : ℝ) : Prop where
  pos : 0 < r
  herm : Xᴴ = X
  square : X*X = ((r:ℂ)^2) • 1

/-- Multiplication by i recovers the unnormalized physical gate. -/
def phase (X : Mat ι) (v : ℝ) := X - (Complex.I * (v:ℂ)) • (1 : Mat ι)

omit [Nonempty ι] in
lemma Radius.phase_sq (h : Radius X r) (v : ℝ) :
    (Quantum.phase X v)ᴴ * Quantum.phase X v = (((r^2+v^2:ℝ):ℂ)) • 1 := by
  rw [Quantum.phase, conjTranspose_sub, h.herm, conjTranspose_smul, conjTranspose_one,
    show star (Complex.I * (v:ℂ)) = -(Complex.I * (v:ℂ)) by simp]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, smul_mul_smul_comm,
    Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, h.square]
  rw [show -(Complex.I * (v:ℂ)) * (Complex.I * (v:ℂ)) = (v:ℂ)^2 by
    rw [neg_mul, ← sq, mul_pow, Complex.I_sq]; ring]
  push_cast
  module

omit [Fintype ι] [Nonempty ι] in
lemma phase_adjoint (hx : Xᴴ = X) (v : ℝ) : (phase X v)ᴴ = phase X (-v) := by
  simp [phase, hx]

lemma Radius.left (h : Radius X r) (M : Mat ι) :
    normalizedHS (X*M) = r * normalizedHS M := by
  rw [normalizedHS,normalizedHS,Ward.square_norm (by rw [h.herm,h.square]) h.pos.le,
    mul_div_assoc]

lemma Radius.right (h : Radius X r) (M : Mat ι) :
    normalizedHS (M*X) = r * normalizedHS M := by
  rw [← hs_adjoint, conjTranspose_mul, h.herm, h.left, hs_adjoint]

lemma Radius.phase_left (h : Radius X r) (v : ℝ) (M : Mat ι) :
    normalizedHS (phase X v * M) = Real.sqrt (r^2+v^2) * normalizedHS M := by
  have hh := h.phase_sq v
  have he : ((Real.sqrt (r^2+v^2):ℂ)^2) = ((r^2+v^2:ℝ):ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  rw [normalizedHS,normalizedHS,Ward.square_norm (by rw [hh,he])
    (Real.sqrt_nonneg (r^2+v^2)), mul_div_assoc]

lemma Radius.phase_right (h : Radius X r) (v : ℝ) (M : Mat ι) :
    normalizedHS (M * phase X v) = Real.sqrt (r^2+v^2) * normalizedHS M := by
  rw [← hs_adjoint, conjTranspose_mul, phase_adjoint h.herm, h.phase_left, neg_sq, hs_adjoint]

/-- Separation of the radii, independent of the rapidity. -/
lemma Radius.gap_left (hx : Radius X r) (hy : Radius Y b) (hb : 2*b ≤ r)
    (v : ℝ) (M : Mat ι) :
    r/2 * normalizedHS M ≤ normalizedHS (phase (X+Y) v * M) := by
  have h : r ≤ Real.sqrt (r^2+v^2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have ht := hs_sub (phase (X+Y) v * M) (Y*M)
  rw [← Matrix.sub_mul, show phase (X+Y) v - Y = phase X v by unfold phase; abel,
    hx.phase_left, hy.left] at ht
  linarith only [ht, mul_le_mul_of_nonneg_right h (normalizedHS_nonneg M),
    mul_le_mul_of_nonneg_right hb (normalizedHS_nonneg M)]

lemma Radius.gap_right (hx : Radius X r) (hy : Radius Y b) (hb : 2*b ≤ r)
    (v : ℝ) (M : Mat ι) :
    r/2 * normalizedHS M ≤ normalizedHS (M * phase (X+Y) v) := by
  have he : (X+Y)ᴴ = X+Y := by rw [conjTranspose_add, hx.herm, hy.herm]
  simpa only [← phase_adjoint he, ← conjTranspose_mul, hs_adjoint] using
    hx.gap_left hy hb (-v) Mᴴ

omit [Nonempty ι] in
lemma Radius.phase_factor (hx : Radius X r) (Y : Mat ι) (v : ℝ) :
    X * phase Y v = X * phase (X+Y) v - ((r:ℂ)^2) • 1 := by
  rw [phase, phase, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_add, hx.square]
  abel

omit [Nonempty ι] in
lemma Radius.reversed_factor (hx : Radius X r) (Y : Mat ι) (v : ℝ) :
    phase Y v * X = phase (X+Y) v * X - ((r:ℂ)^2) • 1 := by
  rw [phase, phase, Matrix.sub_mul, Matrix.sub_mul, Matrix.add_mul, hx.square]
  abel

omit [Fintype ι] [Nonempty ι] in
lemma phase_add (X Y : Mat ι) (v : ℝ) : phase (X+Y) v = phase X v + Y := by
  unfold phase
  abel

omit [Nonempty ι] in
lemma comm_phase {H : Mat ι} (h : Commute H X) (v : ℝ) : Commute H (phase X v) :=
  h.sub_right ((Commute.one_right _).smul_right _)

omit [Nonempty ι] in
lemma Radius.factor_gap (hx : Radius X r) {H : Mat ι} (h : Commute H (X+Y)) (v : ℝ) :
    H * (X * phase Y v) - (X * phase Y v) * H =
      (H * X - X * H) * phase (X+Y) v := by
  rw [hx.phase_factor, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, sub_sub_sub_cancel_right, Matrix.sub_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, (comm_phase h v).eq]

/-- This is the identity for the centred logarithmic derivative of the
register interchange. The scalar normalization of the interchange drops out. -/
def Driven (X Y D : Mat ι) (v : ℝ) : Prop :=
  phase (X+Y) v * (D*X-X*D) * phase (X+Y) v = Y*X-X*Y

omit [Nonempty ι] in
lemma Radius.opposite (hx : Radius X r) (Y : Mat ι) (v : ℝ) :
    phase X v * (Y*X-X*Y) * phase X v = -(((r^2+v^2:ℝ):ℂ) • (Y*X-X*Y)) := by
  let D := Y*X-X*Y
  have hc : X*D = -(D*X) := by
    unfold D
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc X X, Matrix.mul_assoc Y X,
      Matrix.mul_assoc X Y, hx.square, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.one_mul]
    abel
  change phase X v * D * phase X v = -(_ • D)
  rw [phase, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hc,
    Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.neg_mul, Matrix.mul_assoc, hx.square, Matrix.mul_smul, Matrix.mul_one,
    smul_sub (Complex.I * (v:ℂ)),smul_neg,smul_smul]
  rw [show Complex.I * (v:ℂ) * (Complex.I * (v:ℂ)) = -((v:ℂ)^2) by
    rw [← sq, mul_pow, Complex.I_sq]; ring]
  push_cast
  module

lemma Radius.mass (hx : Radius X r) : normalizedHS X = r := by
  have he : normalizedHS (1 : Mat ι) = 1 := by
    apply (sq_eq_sq₀ (normalizedHS_nonneg _) zero_le_one).mp
    simp [normalizedHS_sq, tauA_one]
  simpa [he] using hx.left 1

lemma Radius.commutator (hx : Radius X r) (hy : Radius Y b) :
    normalizedHS (Y*X-X*Y) ≤ 2*r*b := by
  refine (hs_sub _ _).trans_eq ?_
  rw [hy.left, hx.left, hx.mass, hy.mass]
  ring

lemma Driven.size {D : Mat ι} (h : Driven X Y D v)
    (hx : Radius X r) (hy : Radius Y b) (hb : 2*b ≤ r) :
    normalizedHS (D*X-X*D) ≤ 8*b/r := by
  let A := D*X-X*D
  have h₁ := hx.gap_right hy hb v (phase (X+Y) v * A)
  have h₂ := hx.gap_left hy hb v A
  have h₃ := hx.commutator hy
  rw [show phase (X+Y) v * A * phase (X+Y) v = Y*X-X*Y from h] at h₁
  rw [le_div_iff₀ hx.pos]
  apply le_of_mul_le_mul_left _ hx.pos
  change r * (normalizedHS A * r) ≤ _
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_left h₂ hx.pos.le]

private lemma scalar_bound {z t : ℝ} (hr : 0 < r) (hy : 0 < b)
    (hb : 2*b ≤ r) (ht : r ≤ t)
    (h : r/2 * (r/2 * (t^2 * z)) ≤ (2*t*b+b^2) * (2*r*b)) :
    z ≤ 20 * b^2 / r^2 := by
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < t^2 by nlinarith)
  have he : (2*t*b+b^2) * (2*r*b) ≤ (2*t*b+t/2*b) * (2*t*b) := by
    have ht' := hr.trans_le ht
    have ha : b^2 ≤ t/2*b := by
      rw [sq]
      gcongr
      linarith
    gcongr
  linarith only [h, he]

/-- The leading commutator is the commutator with a mixed Casimir.
Its error is quadratic in the ratio of the two radii and uniform in v. -/
lemma Driven.expansion {D : Mat ι} (h : Driven X Y D v)
    (hx : Radius X r) (hy : Radius Y b) (hb : 2*b ≤ r) :
    normalizedHS (D*X-X*D + (((r^2+v^2:ℝ):ℂ))⁻¹ • (Y*X-X*Y)) ≤ 20*b^2/r^2 := by
  let W := r^2+v^2
  let t := Real.sqrt W
  let L := phase (X+Y) v
  let U := phase X v
  let A := Y*X-X*Y
  let B := D*X-X*D + (W:ℂ)⁻¹ • A
  have hw : 0 < W := add_pos_of_pos_of_nonneg (sq_pos_of_pos hx.pos) (sq_nonneg _)
  have ht : r ≤ t := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have ht' := hx.pos.trans_le ht
  have hw' : (W:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  have he : L * ((W:ℂ) • B) * L = Y*A*U + U*A*Y + Y*A*Y := by
    rw [show (W:ℂ) • B = (W:ℂ) • (D*X-X*D) + A by
      rw [show B = _ + _ from rfl, smul_add, smul_smul, mul_inv_cancel₀ hw', one_smul],
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [show L*(D*X-X*D)*L = A from h, show L = U+Y from phase_add X Y v,
      Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      show U*A*U = -((W:ℂ) • A) from hx.opposite _ _]
    abel
  have hh : normalizedHS (Y*A*U + U*A*Y + Y*A*Y) ≤ (2*t*b+b^2) * (2*r*b) := by
    apply ((normalizedHS_add_le _ _).trans
      (add_le_add_left (normalizedHS_add_le _ _) _)).trans
    unfold U
    rw [hx.phase_right, hy.left, hy.right, hx.phase_left, hy.right, hy.left]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hx.commutator hy)
      (by have := hy.pos; positivity : 0 ≤ 2*t*b+b^2))
    change t * (b * normalizedHS A) + b * (t * normalizedHS A) +
      b * (b * normalizedHS A) = (2*t*b+b^2)*normalizedHS A
    ring
  have h₁ := hx.gap_right hy hb v (L*((W:ℂ) • B))
  have h₂ := hx.gap_left hy hb v ((W:ℂ) • B)
  rw [hs_smul, Complex.norm_real, Real.norm_of_nonneg hw.le] at h₂
  apply scalar_bound hx.pos hy.pos hb ht
  rw [show t^2=W from Real.sq_sqrt hw.le]
  refine (mul_le_mul_of_nonneg_left h₂ (half_pos hx.pos).le).trans (h₁.trans ?_)
  rw [show phase (X+Y) v = L by rfl, he]
  exact hh

end Kpz.ModeExclusion.Quantum

