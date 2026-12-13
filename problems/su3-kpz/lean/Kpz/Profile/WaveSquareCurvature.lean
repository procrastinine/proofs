module

public import Kpz.Profile.WaveUniformTrace
public import Kpz.Profile.WaveSquareMoment
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Curvature of a unitary path

On the diameter, the norm of every column is constant. Differentiating
this identity twice gives the real curvature of the normalized trace
directly in terms of the Hermitian matrix of first derivatives.
-/

@[expose] public section

noncomputable section

open Matrix Filter Set
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {n : ℕ} {W : ℂ → SquareMatrix n} {B : SquareMatrix n} {R : ℝ}

private lemma Holomorphic.diagonal_curvature (h : Holomorphic W B R) (hr : 0 < R)
    (ha : ∀ i j, AnalyticAt ℂ (fun z => W z i j) 0) (i : Fin n) :
    (iteratedDeriv 2 (fun z => W z i i) 0).re = -(R^2 * ((B*B) i i).re) := by
  let f (k : Fin n) (z : ℂ) := W z k i
  let g (k : Fin n) := deriv (f k)
  have hd (k : Fin n) : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), HasDerivAt (fun x : ℝ => f k x) (g k t) t := by
    have hc : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 0) (𝓝 0) := by
      simpa using Complex.continuous_ofReal.tendsto (0 : ℝ)
    filter_upwards [hc.eventually (ha k i).eventually_analyticAt] with t ht
    exact (ht.differentiableAt.hasDerivAt).comp_ofReal
  have he : (fun _ : ℝ => (1:ℂ)) =ᶠ[𝓝 (0:ℝ)]
      (fun x : ℝ => ∑ k, star (f k x) * f k x) := by
    filter_upwards [Icc_mem_nhds (show (-1:ℝ) < 0 by norm_num) zero_lt_one] with t ht
    have he' := congrArg (fun M : SquareMatrix n => M i i) (h.diameter t (abs_le.mpr ht))
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply_eq] using he'.symm
  have hv : (fun _ : ℝ => (0:ℂ)) =ᶠ[𝓝 (0:ℝ)]
      (fun x : ℝ => ∑ k, (star (g k x) * f k x + star (f k x) * g k x)) := by
    filter_upwards [eventually_all.mpr hd,he.eventuallyEq_nhds] with t ht he'
    have hb := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (ht k).star.mul (ht k)
    exact (hasDerivAt_const _ _).unique (hb.congr_of_eventuallyEq he')
  have hf (k : Fin n) : HasDerivAt (fun x : ℝ => f k x) (g k 0) 0 := by
    simpa using (hd k).self_of_nhds
  have hg (k : Fin n) : HasDerivAt (fun x : ℝ => g k x) (deriv (g k) 0) 0 := by
    apply HasDerivAt.comp_ofReal (e := g k)
    rw [Complex.ofReal_zero]
    exact (ha k i).deriv.differentiableAt.hasDerivAt
  have hz := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    ((hg k).star.mul (hf k)).add ((hf k).star.mul (hg k))
  have heq := (hz.congr_of_eventuallyEq hv).unique (hasDerivAt_const _ _)
  have hh (k : Fin n) : star (g k 0) * g k 0 = (R : ℂ)^2 * (B i k * B k i) := by
    have hk : g k 0 = Complex.I*R*B k i := (h.derivative k i).deriv
    rw [hk,star_mul,star_mul,(h.hermitian hr).apply]
    simp only [Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
    ring_nf
    simp [Complex.I_sq]
  simp only [Complex.ofReal_zero, show ∀ k, f k 0 = if k = i then 1 else 0 from
    fun k => by simp [f,h.centre,Matrix.one_apply], hh,apply_ite star,star_one,star_zero,
    ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,← Finset.mul_sum] at heq
  rw [iteratedDeriv_succ,iteratedDeriv_one]
  change (deriv (g i) 0).re = _
  simp only [← Matrix.mul_apply] at heq
  have hreal := congrArg Complex.re heq
  simp [← Complex.ofReal_pow] at hreal
  linarith

theorem Holomorphic.curvature (h : Holomorphic W B R) (hr : 0 < R)
    (ha : ∀ i j, AnalyticAt ℂ (fun z => W z i j) 0) :
    (iteratedDeriv 2 (fun z => Square.normalized (W z)) 0).re = -(R^2 * work B / n) := by
  simp only [Square.normalized,Matrix.trace,Matrix.diag_apply]
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sum (f := fun i z => W z i i)
    (fun i _ => (ha i i).contDiffAt)]
  simp only [Complex.mul_re,Complex.inv_re,Complex.inv_im,Complex.natCast_re,
    Complex.natCast_im,Complex.normSq_natCast, Complex.re_sum,
    h.diagonal_curvature hr ha,Finset.sum_neg_distrib,← Finset.mul_sum,work,Matrix.trace,
    Matrix.diag_apply]
  by_cases hn : n = 0
  · simp [hn]
  · field_simp
    ring

end Kpz.Profile.UniformColour.Certificate.Angular
