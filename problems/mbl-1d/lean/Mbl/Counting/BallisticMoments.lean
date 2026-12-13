module

public import Mbl.Counting.QuasimodeBox
public import Mbl.Counting.BlockTrace

/-!
# Second and fourth moments of a two-measurement transfer

Both marginals equal the tracial spectral law. Hence the moment of
their difference is controlled by the corresponding moment of the
measured observable about any common center. The estimates allow
arbitrary dependence between the two readings.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.Ballistic

open Matrix Finset MeasureTheory Mbl.TraceBasis Mbl.Memory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {K I : Type*} [Fintype K] [DecidableEq K] [Fintype I]
    {P : I → Matrix K K ℂ} {H J : Matrix K K ℂ}
    {s c δ C : ℝ}

private lemma charge_mul (hp : Projective P) (m n : I → ℝ) :
    charge P m * charge P n = charge P (fun i => m i*n i) := by
  change charge P m * (∑ i, n i • P i) = ∑ i, (m i*n i) • P i
  rw [Matrix.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm,charge_left hp,smul_smul,mul_comm]

theorem charge_trace_square (hp : Projective P) (m : I → ℝ) :
    hsSq (charge P m) = ∑ i, m i ^ 2 * hsSq (P i) := by
  rw [hsSq,(charge_hermitian hp m).isSelfAdjoint.star_eq,charge_mul hp]
  simpa only [sq,Mbl.LateTime.normalizedTrace] using
    Block.charge_mean hp (fun i => m i*m i)

variable (X : QuasimodeBox)

/-- The measured observable with any scalar center removed. -/
def centered (u : ℝ) := charge X.P X.m - u • (1 : Matrix X.K X.K ℂ)

lemma centered_eq (u : ℝ) : centered X u = charge X.P (fun i => X.m i-u) := by
  simp only [centered,charge,sub_smul,sum_sub_distrib,← Finset.smul_sum,
    sum_projections X.hp]

lemma second_identity (u : ℝ) :
    hsSq (centered X u) = ∑ i, (X.m i-u)^2 * hsSq (X.P i) := by
  rw [centered_eq,charge_trace_square X.hp]

lemma fourth_identity (u : ℝ) :
    hsSq ((centered X u)^2) = ∑ i, (X.m i-u)^4 * hsSq (X.P i) := by
  rw [centered_eq,sq,charge_mul X.hp,charge_trace_square X.hp]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- Moment of the difference of the measured values. -/
def transferMoment (t : ℝ) (n : ℕ) :=
  ∫ x, x^n ∂(X.law t : Measure ℝ)

theorem transfer_sum (t : ℝ) (n : ℕ) :
    transferMoment X t n = ∑ a, X.weight t a * (X.m a.2-X.m a.1)^n :=
  X.integral_law t _

theorem transfer_variance (t : ℝ) :
    transferMoment X t 2 = variance X.P X.m X.H t := by
  rw [transfer_sum,Fintype.sum_prod_type,variance]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _

theorem two_marginals (t : ℝ) (f : X.I → ℝ) :
    (∑ a, X.weight t a * (f a.1 + f a.2)) = 2 * ∑ i, f i * hsSq (X.P i) := by
  let V := propagator X.H (-t)
  have hu : V ∈ unitary (Matrix X.K X.K ℂ) := propagator_unitary X.hH.isSelfAdjoint _
  have h₁ : ∑ a, X.weight t a * f a.1 = ∑ i, f i * hsSq (X.P i) := by
    rw [Fintype.sum_prod_type]
    simp only [QuasimodeBox.weight,← Finset.sum_mul]
    exact sum_congr rfl fun i _ => by rw [(tracial_marginals X.hp hu i).1,mul_comm]
  have h₂ : ∑ a, X.weight t a * f a.2 = ∑ i, f i * hsSq (X.P i) := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [QuasimodeBox.weight,← Finset.sum_mul]
    exact sum_congr rfl fun i _ => by rw [(tracial_marginals X.hp hu i).2,mul_comm]
  simp only [mul_add,sum_add_distrib,h₁,h₂,two_mul]

private lemma moment_le (t u d : ℝ) (n : ℕ)
    (h : ∀ x y : ℝ, (y-x)^n ≤ d*((x-u)^n+(y-u)^n)) :
    transferMoment X t n ≤ d*2 * ∑ i, (X.m i-u)^n * hsSq (X.P i) := by
  rw [transfer_sum,mul_assoc,← two_marginals X t (fun i => (X.m i-u)^n),Finset.mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [mul_left_comm d]
  exact mul_le_mul_of_nonneg_left (h _ _) (X.weight_nonneg _ _)

theorem second_upper (t u : ℝ) : transferMoment X t 2 ≤ 4 * hsSq (centered X u) := by
  rw [second_identity,show (4:ℝ) = 2*2 by norm_num]
  exact moment_le X t u 2 2 (fun x y => by nlinarith [sq_nonneg (x+y-2*u)])

theorem fourth_upper (t u : ℝ) :
    transferMoment X t 4 ≤ 16 * hsSq ((centered X u)^2) := by
  rw [fourth_identity,show (16:ℝ) = 8*2 by norm_num]
  refine moment_le X t u 8 4 fun x y => ?_
  have h : (y-x)^2 ≤ 2*((x-u)^2+(y-u)^2) := by nlinarith [sq_nonneg (x+y-2*u)]
  refine le_trans (b := ((y-x)^2)^2) (le_of_eq (by ring))
    ((pow_le_pow_left₀ (sq_nonneg _) h 2).trans ?_)
  nlinarith [sq_nonneg ((x-u)^2-(y-u)^2)]

end Mbl.Counting.Ballistic
