import Kpz.Profile.WaveSquarePairJets
import Kpz.Profile.WaveSquareLead

/-!
# The coefficients of a unit-duration edge

Let the spectral parameter start at zero. The coefficient of its
square has scalar mean, while the linear coefficient has the covariance
of a traceless Hermitian rank-one projection multiplied by i times the
square root of the number of colours plus one.
-/

noncomputable section

open Matrix Filter MeasureTheory Metric ProbabilityTheory Kpz.Lax Kpz.CurrentBound Kpz.Profile.Scatter
open scoped Topology Matrix.Norms.Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Square.Disk Square.AnalyticSample

variable {n : ℕ}

lemma site_first (P : Plane (Fin n)) (i j : Fin n) :
    slopeAt (siteEntry i j) 0 P = Complex.I * centeredPlane P i j :=
  (Word.letter_deriv false P Complex.I i j).deriv

private lemma sum_exps (a b p q : ℂ) :
    iteratedDeriv 2 (fun z => Complex.exp (z*a)*p + Complex.exp (z*b)*q) 0 =
    a^2*p + b^2*q := by
  have hd (z : ℂ) := (((hasDerivAt_id' z).mul_const a).cexp.mul_const p).add
    (((hasDerivAt_id' z).mul_const b).cexp.mul_const q)
  have he : deriv (fun z => Complex.exp (z*a)*p + Complex.exp (z*b)*q) =
      fun z => Complex.exp (z*a)*(a*p) + Complex.exp (z*b)*(b*q) := by
    funext z
    simpa only [one_mul,mul_assoc] using! (hd z).deriv
  simp only [show (2:ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_zero,he]
  have hs := ((((hasDerivAt_id' (0:ℂ)).mul_const a).cexp.mul_const (a*p)).add
    (((hasDerivAt_id' (0:ℂ)).mul_const b).cexp.mul_const (b*q))).deriv
  simpa only [zero_mul,Complex.exp_zero,one_mul,show (1:ℕ)+1=2 from rfl,sq,mul_assoc] using! hs

lemma site_second (P : Plane (Fin n)) (i j : Fin n) :
    twice (siteEntry i j) P = (2*(n:ℂ)⁻¹-1) * centeredPlane P i j +
      (((n:ℂ)⁻¹)^2-(n:ℂ)⁻¹) * (1:SquareMatrix n) i j := by
  let a := Complex.I*(1-(n:ℂ)⁻¹)
  let b := -Complex.I*(n:ℂ)⁻¹
  let y := P.val i j
  let x := (1:SquareMatrix n) i j
  have he : (fun z => siteEntry i j z P) = fun z =>
      Complex.exp (z*a)*y + Complex.exp (z*b)*(x-y) := by
    funext z
    rw [show z*a = -(z*Complex.I)/n + z*Complex.I from by unfold a; rw [div_eq_mul_inv]; ring,
      show z*b = -(z*Complex.I)/n from by unfold b; rw [div_eq_mul_inv]; ring,Complex.exp_add]
    simp only [siteEntry,patch,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,y,x]
    ring
  rw [twice,he,sum_exps]
  simp only [a,b,x,y,centeredPlane,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    mul_pow,neg_sq,Complex.I_sq]
  ring

variable [NeZero n]

lemma mean_coeff (i j : Fin n) :
    (∫ A, twice (component i j) A ∂unitMeasure n) =
      (-2*Square.Cauchy.half n) * (1:SquareMatrix n) i j := by
  have hi : Integrable (fun P => centeredPlane P i j) (lineLaw n) :=
    Coherent.integrable_cont (Word.direction_continuous false i j)
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  rw [twice_mean]
  simp_rw [site_second]
  rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,
    centered_entry,integral_const,probReal_univ,one_smul,Square.Cauchy.half,Square.Cauchy.weight]
  field_simp
  ring

theorem slope_covariance (i j k l : Fin n) :
    (∫ A, slopeAt (component i j) 0 A * slopeAt (component k l) 0 A ∂unitMeasure n) =
      ((n:ℂ)⁻¹)^2 * (1:SquareMatrix n) i j * (1:SquareMatrix n) k l -
        (n:ℂ)⁻¹ * (1:SquareMatrix n) i l * (1:SquareMatrix n) k j := by
  rw [slopes]
  simp_rw [site_first]
  have hc : Continuous (fun P : Plane (Fin n) =>
      Complex.I * centeredPlane P i j * (Complex.I * centeredPlane P k l)) :=
    (continuous_const.mul (Word.direction_continuous false i j)).mul
      (continuous_const.mul (Word.direction_continuous false k l))
  rw [lineLaw,orbitLaw,integral_map (orbitMap_continuous _).aemeasurable hc.aestronglyMeasurable,
    ← integral_const_mul,← first_column.noise_covariance]
  apply integral_congr_ae
  filter_upwards with U
  have hp (a b : Fin n) :
      (orbitMap (basePlane n) U).val a b = Square.Line.entry a b (U.val.col 0) := by
    rw [rotation_line,Matrix.mul_apply,Fin.sum_univ_one]
    rfl
  simp only [Line.noise,Matrix.of_apply,centeredPlane,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,hp]
  rw [mul_mul_mul_comm Complex.I,Complex.I_mul_I,mul_mul_mul_comm (Line.scalar n),Line.scalar_sq]
  ring

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical
