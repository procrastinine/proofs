module

public import Kpz.Profile.WaveUniformDeterminant

/-!
# A matrix function on a lower half disk

Unitarity on the diameter makes the derivative skew Hermitian.
A constant determinant fixes its trace. We also record the formula
for the derivative after compression to a fixed orthonormal frame.
-/

@[expose] public section

noncomputable section

open Matrix Set Filter
open scoped Topology Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {k n : ℕ} {W : ℂ → SquareMatrix n} {B : SquareMatrix n} {R : ℝ}

/-- The argument of the matrix function is measured in units of R.
Thus i times B is the derivative in the original coordinate. -/
structure Holomorphic (W : ℂ → SquareMatrix n) (B : SquareMatrix n) (R : ℝ) : Prop where
  regular : ∀ i j, ContDiffOn ℂ 1 (fun z => W z i j) Arc.lower
  centre : W 0 = 1
  derivative : ∀ i j, HasDerivAt (fun z => W z i j) (((Complex.I * R) • B) i j) 0
  determinant : ∀ z ∈ Arc.lower, (W z).det = 1
  diameter : ∀ t : ℝ, |t| ≤ 1 → (W t)ᴴ * W t = 1

lemma Holomorphic.traceless (h : Holomorphic W B R) (hr : 0 < R) : trace B = 0 := by
  have ht := deriv_det_trace h.derivative h.centre h.determinant
  rw [trace_smul,smul_eq_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_left (mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr hr.ne'))

lemma Holomorphic.hermitian (h : Holomorphic W B R) (hr : 0 < R) : B.IsHermitian := by
  have hd (i j : Fin n) : HasDerivAt (fun x : ℝ => W x i j) (Complex.I*R*B i j) 0 := by
    apply HasDerivAt.comp_ofReal (e := fun z => W z i j)
    rw [Complex.ofReal_zero]
    exact h.derivative i j
  apply Matrix.IsHermitian.ext
  intro i j
  have ht := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hd k i).star.mul (hd k j)
  have he : (fun _ : ℝ => (1 : SquareMatrix n) i j) =ᶠ[𝓝 (0:ℝ)]
      (fun x : ℝ => ∑ k, star (W x k i) * W x k j) := by
    filter_upwards [Icc_mem_nhds (show (-1:ℝ) < 0 by norm_num) zero_lt_one] with t ht
    have he' := congrArg (fun M : SquareMatrix n => M i j) (h.diameter t (abs_le.mpr ht))
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply] using he'.symm
  have hi := (ht.congr_of_eventuallyEq he).unique (hasDerivAt_const _ _)
  simp [h.centre,Matrix.one_apply,Finset.sum_add_distrib,ite_mul,mul_ite] at hi
  apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'))
  rw [Complex.star_def]
  linear_combination -hi

lemma Holomorphic.on_arc (h : Holomorphic W B R) :
    ContinuousOn (fun θ => W (Arc.arc θ)) (Icc (0:ℝ) Real.pi) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_matrix
  intro i j
  have hc : Continuous Arc.arc := by unfold Arc.arc; fun_prop
  exact continuousOn_iff_continuous_domRestrict.mp
    ((h.regular i j).continuousOn.comp hc.continuousOn (fun _ ht => Arc.lower_arc ht))

lemma Holomorphic.block_smooth (h : Holomorphic W B R) (T : Matrix (Fin n) (Fin k) ℂ) :
    ContDiffOn ℂ 1 (fun z => (Tᴴ * W z * T).det) Arc.lower := by
  apply smooth_det (W := fun z => Tᴴ * W z * T)
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum fun p _ => (ContDiffOn.sum fun q _ =>
    contDiffOn_const.mul (h.regular q p)).mul contDiffOn_const

lemma Holomorphic.block_trace (h : Holomorphic W B R)
    {T : Matrix (Fin n) (Fin k) ℂ} (ht : Tᴴ * T = 1) :
    HasDerivAt (fun z => (Tᴴ * W z * T).det) (Complex.I * R * trace (Tᴴ * B * T)) 0 := by
  rw [← smul_eq_mul,← trace_smul,← Matrix.smul_mul,← Matrix.mul_smul]
  apply deriv_det (W := fun z => Tᴴ * W z * T) _ (by rw [h.centre,Matrix.mul_one,ht])
  intro i j
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun p _ => (HasDerivAt.fun_sum fun q _ =>
    (h.derivative q p).const_mul (Tᴴ i q)).mul_const (T p j)

end Kpz.Profile.UniformColour.Certificate.Angular
