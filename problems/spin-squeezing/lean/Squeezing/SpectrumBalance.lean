module

public import Squeezing.SpectrumLine

@[expose] public section

/-!
# Energy steps in a finite Gibbs spectrum
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology

/-- In dimensionless variables ε is the spacing of normalized charges q and
r * ε * z is the energy increment multiplied by inverse temperature. In
the spin application r = β / χ, q = Q / √N, z = χ √N ΔE and
a i j is the squared transition matrix element divided by m². -/
structure Gibbs (r ε : ℝ) where
  State : Type
  finite : Fintype State
  p : State → ℝ
  prob : ∀ i, 0 ≤ p i
  sum : ∑ i, p i = 1
  q : State → ℝ
  z : State → State → ℝ
  a : State → State → ℝ
  pos : ∀ i j, 0 ≤ a i j
  step : ∀ i j, a i j ≠ 0 → q j = q i + ε
  balance : ∀ i j, p j = p i * Real.exp (-(r*ε*z i j))
  scale : 0 < r
  spacing : 0 < ε

attribute [instance] Gibbs.finite

variable {r ε : ℝ}

theorem exp_gap {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : y = x*Real.exp (-t)) :
    |t*x-(x-y)| ≤ (x+y)*t^2 := by
  have hu : x-y ≤ t*x := by
    rw [h]
    linear_combination x * Real.add_one_le_exp (-t)
  have hv : t*y ≤ x-y := by
    have h' : y * Real.exp t = x := by
      rw [h,mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
    linear_combination y * Real.add_one_le_exp t + h'
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  rcases le_total 0 t with ht|ht
  · linear_combination hv + t*hu + mul_nonneg hy (sq_nonneg t)
  · have ht' := neg_nonneg.mpr ht
    linear_combination hv + (-t)*hv + mul_nonneg hx (sq_nonneg t)

namespace Gibbs

variable (g : Gibbs r ε)

def law : Law where
  Index := g.State × g.State
  finite := inferInstance
  weight x := r*g.p x.1*g.a x.1 x.2
  positive _ := mul_nonneg (mul_nonneg g.scale.le (g.prob _)) (g.pos _ _)
  charge x := g.q x.1
  gap x := g.z x.1 x.2

def row (i : g.State) := ∑ j, g.a i j
def col (i : g.State) := ∑ j, g.a j i
def defect := ∑ i, g.p i * |g.row i - 1|
def asymmetry := ∑ i, g.p i * |g.row i - g.col i|
def moment := ∑ i, g.p i * g.q i ^ 2
def gaps := ∑ i, ∑ j, (g.p i+g.p j)*g.a i j*(g.z i j)^2

theorem average (f : g.law.Index → ℝ) :
    g.law.avg f = ∑ i, ∑ j, r*g.p i*g.a i j*f (i,j) := Fintype.sum_prod_type _

theorem charge_avg (f : ℝ → ℝ) :
    g.law.avg (fun i => f (g.law.charge i)) = ∑ i, r*g.p i*g.row i*f (g.q i) := by
  rw [g.average]
  simp only [row,Finset.mul_sum,Finset.sum_mul]
  rfl

theorem total : g.law.total ≤ r*g.gaps := by
  rw [Law.total,g.average,gaps,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  change r*g.p i*g.a i j*g.z i j^2 ≤ _
  have h := g.scale
  have hp := g.pos i j
  have hq := g.prob j
  linarith only [show 0 ≤ r*g.p j*g.a i j*g.z i j^2 by positivity]

def test (f : ℝ → ℝ) := g.law.avg (fun i => g.law.gap i * f (g.law.charge i))

def difference (f : ℝ → ℝ) :=
  ∑ i, g.p i * (g.row i*f (g.q i)-g.col i*f (g.q i-ε))

theorem shift (f : ℝ → ℝ) :
    g.difference f = ∑ i, ∑ j, (g.p i-g.p j)*g.a i j*f (g.q i) := by
  simp only [difference,row,col,Finset.sum_mul,mul_sub,Finset.mul_sum,
    Finset.sum_sub_distrib,sub_mul]
  rw [Finset.sum_comm (f:=fun i j => g.p i*(g.a j i*f (g.q i-ε)))]
  congr 1
  · exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : g.a i j = 0
    · simp [h]
    rw [g.step i j h,add_sub_cancel_right]
    ring

/-- The exact charge step gives an integration by parts estimate independent of
the maximum energy. Only the two thermal second moments of the gap enter. -/
theorem ward {f : ℝ → ℝ} {K : ℝ} (_hk : 0 ≤ K) (hf : ∀ x, |f x| ≤ K) :
    |ε*g.test f-g.difference f| ≤ K*(r*ε)^2*g.gaps := by
  rw [test,g.average,g.shift,gaps,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun j _ => ?_
  change |ε*(r*g.p i*g.a i j*(g.z i j*f (g.q i))) -
    (g.p i-g.p j)*g.a i j*f (g.q i)| ≤ _
  have h := exp_gap (g.prob i) (g.prob j) (g.balance i j)
  have hp := g.pos i j
  rw [show ε*(r*g.p i*g.a i j*(g.z i j*f (g.q i))) -
    (g.p i-g.p j)*g.a i j*f (g.q i) =
    ((r*ε*g.z i j)*g.p i-(g.p i-g.p j))*g.a i j*f (g.q i) by ring,
    abs_mul,abs_mul,abs_of_nonneg hp]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right h hp) (hf _)
    (abs_nonneg _) (mul_nonneg (le_trans (abs_nonneg _) h) hp)).trans_eq (by ring)

end Gibbs

end Squeezing.RotationSpectrum
