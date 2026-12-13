module

public import Mbl.Counting.EnergySchmidtBlocks
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A contractive resolvent for the Schmidt coefficient matrix

Work in eigenbases of the two uncoupled halves. Exponential averaging
of the two separated unitary groups multiplies each matrix entry by a
scalar resolvent. This is contractive in the largest Schmidt amplitude.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.SchmidtFilter

open Matrix Finset MeasureTheory Mbl.Probability.Packet
open scoped Matrix.Norms.L2Operator

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

/-- The detuning is a sum of the two half energies, with the energy
center absorbed into the second. -/
def factor (s : ℝ) : ℂ := 1 / (1 - (s:ℂ) * Complex.I)

def applyFilter (u : L → ℝ) (v : R → ℝ) (X : Matrix L R ℂ) : Matrix L R ℂ :=
  Matrix.of fun i j => factor (u i + v j) * X i j

private def phase (u : L → ℝ) (t : ℝ) : Matrix L L ℂ :=
  diagonal fun i => Complex.exp (((u i * t:ℝ):ℂ)*Complex.I)

private lemma phase_bound (u : L → ℝ) (t : ℝ) : ‖phase u t‖ ≤ 1 := by
  rw [phase,l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i =>
    (Complex.norm_exp_ofReal_mul_I _).le)

private def avg (u : L → ℝ) (v : R → ℝ) (X : Matrix L R ℂ) (t : ℝ) :=
  Real.exp (-t) • (phase u t * X * phase v t)

private lemma avg_norm (u : L → ℝ) (v : R → ℝ) (X : Matrix L R ℂ) (t : ℝ) :
    ‖avg u v X t‖ ≤ Real.exp (-t) * ‖X‖ := by
  rw [avg,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  gcongr
  refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (phase_bound v t)).trans ?_)
  exact (l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (phase_bound u t))

private lemma avg_entry (u : L → ℝ) (v : R → ℝ) (X : Matrix L R ℂ)
    (t : ℝ) (i : L) (j : R) :
    avg u v X t i j =
      Complex.exp ((-1 + ((u i + v j : ℝ):ℂ) * Complex.I) * t) * X i j := by
  change Real.exp (-t) • ((phase u t * X * phase v t) i j) = _
  simp only [phase,Complex.real_smul,diagonal_mul,mul_diagonal,
    Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_add]
  rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add]
  rw [mul_right_comm _ (X i j), ← Complex.exp_add]
  congr 2
  ring

theorem contractive (u : L → ℝ) (v : R → ℝ) (X : Matrix L R ℂ) :
    ‖applyFilter u v X‖ ≤ ‖X‖ := by
  have hc : Continuous (avg u v X) := by
    refine continuous_matrix fun i j => ?_
    simp_rw [avg_entry]
    fun_prop
  have he : IntegrableOn (fun t : ℝ => Real.exp (-t) * ‖X‖) (Set.Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).mul_const _
  have hi : IntegrableOn (avg u v X) (Set.Ioi 0) :=
    he.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall (avg_norm _ _ _))
  have ha : applyFilter u v X = ∫ t in Set.Ioi (0:ℝ), avg u v X t := by
    ext i j
    let l := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
    change factor _ * X i j = l (∫ t in Set.Ioi (0:ℝ), avg u v X t)
    rw [← l.integral_comp_comm hi]
    change _ = ∫ t in Set.Ioi (0:ℝ), avg u v X t i j
    simp_rw [avg_entry]
    rw [integral_mul_const, integral_exp_mul_complex_Ioi (by simp)]
    simp only [Complex.ofReal_zero, mul_zero,Complex.exp_zero,factor]
    rw [show -1 + ((u i + v j:ℝ):ℂ) * Complex.I =
      -(1-((u i + v j:ℝ):ℂ) * Complex.I) by ring, neg_div_neg_eq]
  rw [ha]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono hi.norm he (avg_norm _ _ _)).trans_eq ?_)
  rw [integral_mul_const,integral_exp_neg_Ioi_zero,one_mul]


omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
lemma factor_sq (s : ℝ) : ‖factor s‖^2 = 1/(1+s^2) := by
  rw [factor,norm_div,norm_one,div_pow,one_pow,Complex.sq_norm]
  congr 1
  simp [Complex.normSq_apply,pow_two]

/-- The separated energy minus the center acting on the coefficient
matrix. The vectors u and v are already in units of the filter width. -/
def residual (u : L → ℝ) (v : R → ℝ) (X : Matrix L R ℂ) :=
  Matrix.of fun i j => ((u i + v j:ℝ):ℂ) * X i j

theorem filter_loss (u : L → ℝ) (v : R → ℝ) (X : Matrix L R ℂ) :
    ‖X - applyFilter u v X‖ ≤ ‖residual u v X‖ := by
  have he : X - applyFilter u v X =
      (-Complex.I) • applyFilter u v (residual u v X) := by
    ext i j
    simp only [Matrix.sub_apply,applyFilter,Matrix.of_apply,residual,Matrix.smul_apply,smul_eq_mul,
      factor]
    have hn : 1-((u i + v j:ℝ):ℂ)*Complex.I ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
    field_simp
    ring
  rw [he,norm_smul,norm_neg, Complex.norm_I, one_mul]
  exact contractive _ _ _

/-- The spectral weight of a single left energy in the original vector. -/
def rowWeight (X : Matrix L R ℂ) (i : L) := ∑ j, ‖X i j‖^2

def kernel (u : L → ℝ) (X : Matrix L R ℂ) (z : ℝ) :=
  ∑ i, rowWeight X i * (1/(1+(u i + z)^2))

omit [Fintype L] [DecidableEq L] [DecidableEq R] in
private theorem filtered_row (u : L → ℝ) (v : R → ℝ) (X : Matrix L R ℂ)
    (y : R → ℂ) (i : L) :
    ‖(applyFilter u v X *ᵥ y) i‖^2 ≤
      rowWeight X i * ∑ j, 1/(1+(u i + v j)^2)*‖y j‖^2 := by
  let a (j : R) := star (X i j)
  let b (j : R) := factor (u i + v j) * y j
  have he : (applyFilter u v X *ᵥ y) i = star a ⬝ᵥ b := by
    simp only [mulVec,dotProduct,Pi.star_apply,star_star,a,b,applyFilter,Matrix.of_apply]
    exact sum_congr rfl fun j _ => by ring
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (dot_bound a b) 2).trans_eq ?_
  simp only [mul_pow,size_sq,a,b,norm_star,norm_mul,factor_sq,rowWeight]

omit [DecidableEq L] in
theorem kernel_bound (u : L → ℝ) (v : R → ℝ) (X : Matrix L R ℂ)
    {d : ℝ} (hd : 0 ≤ d) (hh : ∀ z, kernel u X z ≤ d) :
    ‖applyFilter u v X‖^2 ≤ d := by
  rw [← Real.le_sqrt (norm_nonneg _) hd,l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun y => ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hd]
  change size (applyFilter u v X *ᵥ y.ofLp)^2 ≤ d * size y.ofLp^2
  rw [size_sq,size_sq,mul_sum]
  refine (sum_le_sum (s := univ) (fun i _ => filtered_row u v X y.ofLp i)).trans ?_
  simp_rw [mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hh (v j)) (sq_nonneg _)

/-- The loss in largest Schmidt amplitude uses only an operator norm
for the separated residual. This is stronger than a Frobenius bound
when the residual comes from a sum of boundary products. -/
theorem weighted (u : L → ℝ) (v : R → ℝ) (X : Matrix L R ℂ)
    {d ε : ℝ} (hd : 0 ≤ d) (hh : ∀ z, kernel u X z ≤ d)
    (hr : ‖residual u v X‖ ≤ ‖X‖/2 + ε) :
    ‖X‖^2 ≤ 8*d + 8*ε^2 := by
  have hy := kernel_bound u v X hd hh
  have ht := norm_sub_norm_le X (applyFilter u v X)
  have hg := filter_loss u v X
  have hm : ‖X‖ ≤ 2*(‖applyFilter u v X‖ + ε) := by linarith
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hm 2, hy,
    sq_nonneg (‖applyFilter u v X‖ - ε)]

end Mbl.Counting.SchmidtFilter

