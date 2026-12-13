module

public import Squeezing.SpectrumBalance

@[expose] public section

/-!
# A finite sum rule for Gibbs transitions

The signed first moment of upward and downward transitions controls
the second moment of the frequency law. Detailed balance bounds the
error by a third moment times the charge spacing. The fourth moment
then controls the loss of power at a finite readout time.
-/

noncomputable section
namespace Squeezing.Layer.Thermal

open RotationSpectrum

variable {r ε : ℝ} (g : Gibbs r ε)

def directed (f : ℝ → ℝ) := ∑ i, ∑ j, g.p i*g.a i j*f (g.z i j)

def backward (f : ℝ → ℝ) := ∑ i, ∑ j, g.p j*g.a i j*f (g.z i j)

def symmetricMoment (k : ℕ) :=
  ∑ i, ∑ j, (g.p i+g.p j)*g.a i j*|g.z i j|^k

def signed := directed g id - backward g id

theorem directed_sum {v : g.State → ℝ} (hv : ∀ i j, g.a i j ≠ 0 → g.z i j = v i)
    (f : ℝ → ℝ) :
    directed g f = ∑ i, g.p i * (g.row i * f (v i)) := by
  simp only [directed,Gibbs.row,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    by_cases h : g.a i j = 0
    · simp [h]
    rw [hv i j h,mul_assoc]

theorem backward_sum {v : g.State → ℝ} (hv : ∀ i j, g.a i j ≠ 0 → g.z i j = v j)
    (f : ℝ → ℝ) :
    backward g f = ∑ i, g.p i * (g.col i * f (v i)) := by
  rw [backward,Finset.sum_comm]
  simp only [Gibbs.col,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    by_cases h : g.a j i = 0
    · simp [h]
    rw [hv j i h,mul_assoc]

theorem symmetric_eq (k : ℕ) :
    symmetricMoment g k = directed g (fun x => |x|^k) + backward g (fun x => |x|^k) := by
  simp only [symmetricMoment,add_mul,Finset.sum_add_distrib,directed,backward]

theorem symmetric_two : symmetricMoment g 2 = g.gaps := by
  simp only [symmetricMoment,Gibbs.gaps,sq_abs]

theorem total_eq : g.law.total = r*directed g (fun x => x^2) := by
  rw [Law.total,g.average,directed]
  simp only [Finset.mul_sum,mul_assoc]
  rfl

theorem signed_eq : signed g = ∑ i, ∑ j, (g.p i-g.p j)*g.a i j*g.z i j := by
  simp only [signed,directed,backward,id,sub_mul,Finset.sum_sub_distrib]

theorem sum_rule :
    |g.law.total - signed g / ε| ≤ r^2*ε*symmetricMoment g 3 := by
  have he := g.spacing
  rw [sub_div' he.ne',abs_div,abs_of_pos he,div_le_iff₀ he,mul_comm (r^2*ε*symmetricMoment g 3) ε,
    show ε*(r^2*ε*symmetricMoment g 3) = (r*ε)^2*symmetricMoment g 3 by ring,
    signed_eq,Law.total,g.average,symmetricMoment,Finset.sum_mul,Finset.mul_sum,
    ←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun j _ => ?_
  change |r*g.p i*g.a i j*g.z i j^2*ε - (g.p i-g.p j)*g.a i j*g.z i j| ≤ _
  have h := exp_gap (g.prob i) (g.prob j) (g.balance i j)
  have hp := g.pos i j
  rw [show r*g.p i*g.a i j*g.z i j^2*ε - (g.p i-g.p j)*g.a i j*g.z i j =
      ((r*ε*g.z i j)*g.p i-(g.p i-g.p j))*g.a i j*g.z i j by ring,
    abs_mul,abs_mul,abs_of_nonneg hp,pow_succ _ 2,sq_abs]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hp)
    (abs_nonneg _)).trans_eq (by ring)

theorem power_loss (u : ℝ) :
    |g.law.power u-g.law.total| ≤ (u/2)^2*r*symmetricMoment g 4 := by
  have hp : g.law.power u ≤ g.law.total := g.law.avg_mono fun i =>
    mul_le_of_le_one_right (sq_nonneg _) (Law.sinc_cap _)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hp),Law.total,Law.power,g.average,
    g.average,symmetricMoment,Finset.mul_sum,←Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  change r*g.p i*g.a i j*g.z i j^2 - r*g.p i*g.a i j*
    (g.z i j^2*Real.sinc (u*g.z i j/2)^2) ≤ _
  have hr := g.scale
  have ha := g.pos i j
  have hi := g.prob i
  have hj := g.prob j
  rw [show |g.z i j|^4 = g.z i j^4 by rw [show 4=2*2 from rfl,pow_mul,sq_abs,pow_mul]]
  linear_combination r*g.p i*g.a i j*g.z i j^2 * Law.sinc_floor (u*g.z i j/2) +
    (by positivity : 0 ≤ (u/2)^2*r*g.p j*g.a i j*g.z i j^4)

end Squeezing.Layer.Thermal
