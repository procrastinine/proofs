import Kpz.Profile.WaveSquareAxisLaw

/-!
# Dilation of the matrix transfer law

Scaling the spectral argument by a real number scales the infinitesimal
tensor generator by its square. The coordinate itself is scaled before
the limiting measures are compared, so there is no assumption of
self-similarity for the random matrices.
-/

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory Kpz.Profile.Scatter Kpz.Lax Kpz.CurrentBound
open scoped Topology Matrix.Norms.Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square

namespace Increments

lemma generator_scale {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {g : ℂ → A} (hg : Differentiable ℂ g) (r : ℂ) :
    generator (fun z => g (r*z)) = r^2 • generator g := by
  have he : deriv (fun z => g (r*z)) = fun z => r • deriv g (r*z) :=
    funext fun z => by simpa only [mul_one] using!
      ((hg (r*z)).hasDerivAt.scomp z ((hasDerivAt_id' z).const_mul r)).deriv
  have h := (((hg.deriv (r*0)).hasDerivAt.scomp 0
    ((hasDerivAt_id' 0).const_mul r)).const_smul r).deriv
  change deriv (fun z => r • deriv g (r*z)) 0 = _ at h
  rw [generator,he,h,mul_one,mul_zero,generator,← mul_smul r r,← sq,smul_comm]

end Increments

namespace Disk.Table

variable {n : ℕ}

def stretch (r : ℝ) : Edge n → Edge n :=
  bundle (fun B z => value B (r*z)) (value_continuous.comp
    (continuous_fst.prodMk (continuous_const.mul continuous_snd)))

lemma stretch_continuous : Continuous (fun p : ℝ × Edge n => stretch p.1 p.2) := by
  apply continuous_pi
  intro i
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous (fun p : (ℝ × Edge n) × ℂ => value p.1.2 (p.1.1*p.2) i.1 i.2)
  exact (value_continuous.comp (continuous_fst.snd.prodMk
    ((Complex.continuous_ofReal.comp continuous_fst.fst).mul continuous_snd))).matrix_elem i.1 i.2

lemma stretch_const (r : ℝ) : Continuous (stretch (n:=n) r) :=
  stretch_continuous.comp (continuous_const.prodMk continuous_id)

lemma stretch_value (r : ℝ) (B : Edge n) (z : ℂ) : value (stretch r B) z = value B (r*z) := rfl

lemma stretch_special {B : Edge n} (h : Special (value B)) (r : ℝ) :
    Special (value (stretch r B)) := by
  refine ⟨fun z i j => (h.analytic (r*z) i j).comp z (differentiableAt_id.const_mul _),?_,
    fun z => h.det (r*z)⟩
  intro z
  simpa only [stretch_value,map_mul,Complex.conj_ofReal] using h.reflect (r*z)

end Disk.Table

end Kpz.Profile.UniformColour.Certificate.Square

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Word

open Square.Increments

variable {n m : ℕ} [NeZero n]

lemma transfer_scale (n : ℕ) [NeZero n] (s : Fin m → Bool) (a : Fin m → ℂ) (r : ℝ) :
    transfer n s (encode s (fun i => r*a i)) =
      fun z => transfer n s (encode s a) (r*z) := by
  have he (i : Fin m) : encode s (fun i => r*a i) i = r*encode s a i := by
    cases h : s i <;> simp [encode,signed,h]
  funext z
  ext x y : 1
  apply integral_congr_ae
  filter_upwards with P
  unfold site tpv
  apply Finset.prod_congr rfl
  intro i _
  dsimp only
  rw [he,mul_left_comm,mul_assoc]

lemma limiting_scale (n : ℕ) [NeZero n] (s : Fin m → Bool) (a : Fin m → ℂ) (r t : ℝ) :
    limiting n s (fun i => r*a i) t = limiting n s a (r^2*t) := by
  unfold limiting
  rw [transfer_scale,generator_scale ((response n s).regular _),← Complex.ofReal_pow,
    Complex.coe_smul,mul_smul,smul_comm]

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Word
