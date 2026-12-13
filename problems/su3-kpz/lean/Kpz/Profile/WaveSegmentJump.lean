import Kpz.Profile.WaveSegmentDirected

/-!
# A finite change of one interval across the matrix factorization
-/

noncomputable section

open MeasureTheory Filter Matrix Real
open scoped ENNReal Topology Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Square.Disk Square.Disk.Table Square.Resampling

namespace Replacement

variable {n : ℕ} {e : Bool} {A B : Table n} {w z : ℂ}


variable {C H : Edge n} {p : Span n}

structure Fits (e : Bool) (p : Span n) (C : Edge n) (A : Table n) : Prop where
  factor : A.Factorization
  start : Table.edge e false A = appendEdge e p.1 (appendEdge e C p.2.1)
  other : Table.edge (!e) false A = p.2.2
  old : Ready p.2.1
  last : Ready p.1
  middle : Ready C

def remainder (e : Bool) (p : Span n) (C : Edge n) (A : Table n) (z : ℂ) :=
  onEdge A (!e) true z⁻¹ * rail e (appendEdge e p.1 C) z

def quotient (e : Bool) (A B : Table n) (z : ℂ) :=
  onEdge A e true z * (onEdge B e true z)⁻¹

def jump (e : Bool) (C H : Edge n) (z : ℂ) :=
  1 - (rail e C z)⁻¹ * rail e H z

lemma rail_unit {X : Edge n} (h : Ready X) (e : Bool) (z : ℂ) :
    IsUnit (rail e X z).det := by
  rw [rail_det h.special]
  exact isUnit_one

lemma Fits.remainder_unit (h : Fits e p C A) (z : ℂ) :
    IsUnit (remainder e p C A z).det := by
  rw [remainder,rail_append,det_mul,det_mul]
  exact (onEdge_unit h.factor _ _ _).mul
    ((rail_unit h.last _ _).mul (rail_unit h.middle _ _))

lemma Fits.decompose (h : Fits e p C A) (hz : z ≠ 0) :
    wave e A z = remainder e p C A z * rail e p.2.1 z := by
  rw [wave_out h.factor _ hz, remainder,show onEdge A e false z = _ from
    congrArg (fun X => rail e X z) h.start]
  simp only [rail_append,Matrix.mul_assoc]

lemma Fits.whole (h : Fits e p C A) (h' : Fits e p H B) (hz : z ≠ 0) :
    wave e A z * (wave e B z)⁻¹ = quotient e A B z := by
  have he : onEdge B (!e) false z⁻¹ = onEdge A (!e) false z⁻¹ := by
    rw [onEdge,onEdge,h.other,h'.other]
  rw [wave_in h.factor _ hz,wave_in h'.factor _ hz,he,Matrix.mul_inv_rev,
    Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ (onEdge_unit h.factor _ _ _)]
  rfl

lemma Fits.part (h : Fits e p C A) (h' : Fits e p H B) (hz : z ≠ 0) :
    remainder e p C A z * (remainder e p H B z)⁻¹ = quotient e A B z := by
  rw [←h.whole h' hz,h.decompose hz,h'.decompose hz,Matrix.mul_inv_rev,Matrix.mul_assoc,
    Matrix.mul_nonsing_inv_cancel_left _ _ (rail_unit h.old _ _)]

lemma Fits.jump_identity (h : Fits e p C A) (h' : Fits e p H B) (hz : z ≠ 0) :
    quotient e A B z - quotient (!e) A B z⁻¹ =
      remainder e p C A z * jump e C H z * (remainder e p H B z)⁻¹ := by
  rw [jump,mul_sub,sub_mul,mul_one,h.part h' hz]
  congr 1
  rw [quotient,remainder,remainder,rail_append,rail_append,
    Matrix.mul_inv_rev,Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv_cancel_left _ _ (rail_unit h.middle _ _),
    Matrix.mul_nonsing_inv_cancel_left _ _ (rail_unit h'.middle _ _),
    Matrix.mul_nonsing_inv_cancel_left _ _ (rail_unit h.last _ _)]

lemma quotient_hol (ha : A.Factorization) (hb : B.Factorization) (e : Bool) (z : ℂ) :
    Hol (quotient e A B) z :=
  (onEdge_hol ha e true z).1.mul (onEdge_hol hb e true z).2

lemma quotient_base (ha : A.Factorization) (hb : B.Factorization) (e : Bool) :
    quotient e A B (-1) = 1 := by
  simp [quotient,onEdge_start ha,onEdge_start hb]

end Replacement

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical
