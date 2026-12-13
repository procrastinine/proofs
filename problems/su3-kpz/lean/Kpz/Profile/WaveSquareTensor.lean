import Kpz.Profile.WaveSquareMatrixResponse
import Kpz.Profile.WaveSquareRails
import Kpz.Profile.WaveSquareCasimir
import Kpz.CurrentBound.Covariance

/-!
# Mixed moments of a single Haar line

A tensor word records a list of matrix entries and conjugate entries
at any finite selection of spectral parameters. To continue the
conjugate entries analytically in the width, transpose their line
projections and conjugate the scalar direction before rescaling.
Centering of the infinitesimal gate gives a centered response even
when all tensor letters use the same random line.
-/

noncomputable section

open Matrix Filter Metric Set MeasureTheory Kpz.Profile.Scatter
open Kpz.Lax Kpz.CurrentBound
open scoped Topology ComplexConjugate Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square.Increments

variable {n m : ℕ}

lemma centered_entry [NeZero n] (i j : Fin n) :
    (∫ P, centeredPlane P i j ∂lineLaw n) = 0 := by
  have hc : Continuous (fun P : Plane (Fin n) => P.val i j) :=
    continuous_subtype_val.matrix_elem i j
  have he : (∫ P, P.val i j ∂lineLaw n) = (n:ℂ)⁻¹ * (1 : SquareMatrix n) i j := by
    rw [lineLaw,orbitLaw,integral_map (orbitMap_continuous _).aemeasurable
      hc.aestronglyMeasurable]
    have hp (U : unitaryGroup (Fin n) ℂ) :
        (orbitMap (basePlane n) U).val i j = Square.Line.entry i j (U.val.col 0) := by
      rw [rotation_line,Matrix.mul_apply,Fin.sum_univ_one]
      rfl
    simp_rw [hp]
    exact first_column.entry_mean i j
  simp only [centeredPlane,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  rw [integral_sub (Coherent.integrable_cont hc) (integrable_const _),he,integral_const,
    probReal_univ,one_smul,sub_self]

namespace Word

abbrev Algebra (n m : ℕ) := Matrix (Cfg n m) (Cfg n m) ℂ

def letter (s : Bool) (P : Plane (Fin n)) (u : ℂ) : SquareMatrix n :=
  if s then (patch P.val u)ᵀ else patch P.val u

def direction (s : Bool) (P : Plane (Fin n)) : SquareMatrix n :=
  if s then (centeredPlane P)ᵀ else centeredPlane P

lemma direction_mean [NeZero n] (s : Bool) (i j : Fin n) :
    (∫ P, direction s P i j ∂lineLaw n) = 0 := by
  cases s
  · exact centered_entry _ _
  · exact centered_entry _ _

lemma direction_continuous (s : Bool) (i j : Fin n) :
    Continuous (fun P : Plane (Fin n) => direction s P i j) := by
  have hc (r t : Fin n) : Continuous (fun P : Plane (Fin n) => centeredPlane P r t) :=
    (continuous_subtype_val.matrix_elem r t).sub continuous_const
  cases s
  · exact hc i j
  · exact hc j i

lemma letter_zero (s : Bool) (P : Plane (Fin n)) : letter s P 0 = 1 := by
  simp [letter,patch]

lemma letter_deriv (s : Bool) (P : Plane (Fin n)) (a : ℂ) (i j : Fin n) :
    HasDerivAt (fun z => letter s P (z*a) i j) (a * direction s P i j) 0 := by
  have h (k l : Fin n) :
      HasDerivAt (fun z => patch P.val (z*a) k l) (a * centeredPlane P k l) 0 := by
    have d := (hasDerivAt_id' (0:ℂ)).mul_const a
    have h' := (d.neg.div_const (n:ℂ)).cexp.fun_mul
      (((d.cexp.sub_const 1).mul_const (P.val k l)).const_add ((1 : SquareMatrix n) k l))
    simp only [patch,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,centeredPlane,
      Matrix.sub_apply]
    convert h' using 1
    simp
    ring
  cases s
  · exact h i j
  · exact h j i

def site (s : Fin m → Bool) (a : Fin m → ℂ) (z : ℂ) (P : Plane (Fin n)) : Algebra n m :=
  tpv (fun k => letter (s k) P (z*a k))

theorem site_continuous (s : Fin m → Bool) (i j : Cfg n m) :
    Continuous (fun p : ((Fin m → ℂ) × ℂ) × Plane (Fin n) =>
      site s p.1.1 p.1.2 p.2 i j) := by
  unfold site tpv
  refine continuous_finsetProd _ fun k _ => ?_
  have hu : Continuous (fun p : ((Fin m → ℂ) × ℂ) × Plane (Fin n) => p.1.2 * p.1.1 k) :=
    continuous_fst.snd.mul ((continuous_apply k).comp continuous_fst.fst)
  have hc (r t : Fin n) : Continuous (fun p : ((Fin m → ℂ) × ℂ) × Plane (Fin n) =>
      patch p.2.val (p.1.2 * p.1.1 k) r t) :=
    (hu.neg.div_const (n:ℂ)).cexp.mul (continuous_const.add
      ((hu.cexp.sub continuous_const).mul (continuous_snd.subtype_val.matrix_elem r t)))
  have hp (b : Bool) : Continuous (fun p : ((Fin m → ℂ) × ℂ) × Plane (Fin n) =>
      letter b p.2 (p.1.2 * p.1.1 k) (i k) (j k)) := by
    cases b
    · exact hc _ _
    · exact hc _ _
  exact hp (s k)

theorem site_regular (s : Fin m → Bool) (a : Fin m → ℂ) (P : Plane (Fin n))
    (i j : Cfg n m) : Differentiable ℂ (fun z => site s a z P i j) := by
  intro z
  unfold site tpv
  refine DifferentiableAt.fun_finsetProd fun k _ => ?_
  have hd := (hasDerivAt_id' z).differentiableAt.mul_const (a k)
  have hc (r t : Fin n) :
      DifferentiableAt ℂ (fun w => patch P.val (w * a k) r t) z :=
    (hd.neg.div_const (n:ℂ)).cexp.mul
      ((hd.cexp.sub_const 1).mul_const (P.val r t) |>.const_add ((1 : SquareMatrix n) r t))
  have hp (b : Bool) :
      DifferentiableAt ℂ (fun w => letter b P (w*a k) (i k) (j k)) z := by
    cases b
    · exact hc _ _
    · exact hc _ _
  exact hp (s k)

lemma site_zero (s : Fin m → Bool) (a : Fin m → ℂ) (P : Plane (Fin n)) :
    site s a 0 P = 1 := by
  simp only [site,zero_mul,letter_zero,tpv_one]

lemma site_centered [NeZero n] (s : Fin m → Bool) (a : Fin m → ℂ) (i j : Cfg n m) :
    (∫ P, deriv (fun z => site s a z P i j) 0 ∂lineLaw n) = 0 := by
  let c (k : Fin m) := ∏ t ∈ Finset.univ.erase k, (1:SquareMatrix n) (i t) (j t)
  let D (k : Fin m) (P : Plane (Fin n)) :=
    c k * (a k * direction (s k) P (i k) (j k))
  have h (P : Plane (Fin n)) : deriv (fun z => site s a z P i j) 0 = ∑ k, D k P := by
    have hd := HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun k z => letter (s k) P (z*a k) (i k) (j k))
      (f' := fun k => a k * direction (s k) P (i k) (j k))
      (fun k _ => letter_deriv _ _ _ _ _)
    simpa only [site,tpv,D,c,zero_mul,letter_zero,smul_eq_mul] using hd.deriv
  have hi (k : Fin m) : Integrable (D k) (lineLaw n) :=
    Coherent.integrable_cont (continuous_const.mul
      (continuous_const.mul (direction_continuous _ _ _)))
  simp_rw [h]
  rw [integral_finsetSum _ (fun k _ => hi k)]
  exact Finset.sum_eq_zero fun k _ => by simp [D,integral_const_mul,direction_mean]

def transfer (n : ℕ) [NeZero n] (s : Fin m → Bool) :=
  expectations (lineLaw n) (site s)

theorem response (n : ℕ) [NeZero n] (s : Fin m → Bool) : Response (transfer n s) :=
  Response.matrix (site_continuous s) (site_regular s) (site_zero s) (site_centered s)

end Word

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
