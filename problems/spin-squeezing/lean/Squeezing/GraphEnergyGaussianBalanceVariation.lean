module

public import Squeezing.GraphEnergyGaussianBalanceAdaptiveGraph

@[expose] public section

/-!
# From square-root comparison to weighted variation

The linear part of the error is estimated against the Gaussian law
alone. The remaining quadratic part is already the squared Hellinger
distance with the same weight.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open GibbsSymmetry RotationSpectrum.Radius

variable {N : ℕ} {w : Magnet N} {β a D : ℝ}
open Finset
variable {m : ℝ}
variable {X Y T : Op N}
variable {ι : Type} [Fintype ι] {f : w.Frame}


def variationCost (d C : ℝ) := d + 2*Real.sqrt (C*d)

theorem weighted_variation {α : Type} (S : Finset α) (r x y : α → ℝ)
    (hr : ∀ i, 0 ≤ r i) {C d : ℝ}
    (hc : ∑ i ∈ S, r i * y i ^ 2 ≤ C)
    (hd : ∑ i ∈ S, r i * (x i-y i)^2 ≤ d) :
    ∑ i ∈ S, r i * |x i^2 - y i^2| ≤ variationCost d C := by
  have hC : 0 ≤ C := le_trans (sum_nonneg fun i _ => mul_nonneg (hr i) (sq_nonneg _)) hc
  have h (i : α) : r i * |x i^2 - y i^2| ≤ r i*(x i-y i)^2 +
      2*(|Real.sqrt (r i)*y i| * |Real.sqrt (r i)*(x i-y i)|) := by
    have hh : |x i^2-y i^2| ≤ (x i-y i)^2 + 2*(|y i| * |x i-y i|) := by
      have he := abs_add_le ((x i-y i)^2) (2*(y i*(x i-y i)))
      rw [abs_of_nonneg (sq_nonneg (x i-y i)),abs_mul,abs_mul,abs_of_pos (two_pos : (0:ℝ)<2),
        show (x i-y i)^2+2*(y i*(x i-y i)) = x i^2-y i^2 by ring] at he
      exact he
    apply (mul_le_mul_of_nonneg_left hh (hr i)).trans_eq
    rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
      mul_mul_mul_comm (Real.sqrt _) _ (Real.sqrt _),←sq,Real.sq_sqrt (hr i)]
    ring
  apply (sum_le_sum (s:=S) fun i _ => h i).trans
  rw [sum_add_distrib,←mul_sum,variationCost]
  refine add_le_add hd (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  apply Real.le_sqrt_of_sq_le
  apply (sum_mul_sq_le_sq_mul_sq S (fun i => |Real.sqrt (r i)*y i|)
    (fun i => |Real.sqrt (r i)*(x i-y i)|)).trans
  simp only [sq_abs,mul_pow,Real.sq_sqrt (hr _)]
  exact mul_le_mul hc hd (sum_nonneg fun i _ => mul_nonneg (hr i) (sq_nonneg _)) hC

def adaptiveVariation (s : ℕ → Resolution w ι) (f : w.Frame) (β a : ℝ) :=
  ∑ i ∈ range (N+1), (1+coordinate N i^2) *
    ∑ l, |(s i).law f β l i - (s i).weight β l * probability N (β*a) i|

theorem adaptive_variation (s : ℕ → Resolution w ι) (hf : Lattice f)
    (hn : 0 < N) (ht : 0 < β*a) {d : ℝ} (hd : adaptiveDistance s f β a ≤ d) :
    adaptiveVariation s f β a ≤ variationCost d (1+momentBound (β*a) 1) := by
  let S := range (N+1) ×ˢ (univ : Finset ι)
  let x := fun p : ℕ × ι => (s p.1).root f β p.2 p.1
  let y := fun p : ℕ × ι => (s p.1).marginal f β p.2 * gaussian N (β*a) p.1
  let r := fun p : ℕ × ι => 1+coordinate N p.1^2
  have hc : ∑ p ∈ S, r p * y p ^ 2 ≤ 1+momentBound (β*a) 1 := by
    simp only [S,r,y,sum_product,mul_pow,←mul_sum,←sum_mul,Resolution.marginal_unit _ hf,
      one_mul]
    have hh := gaussian_moment hn ht 1
    simp only [probability,pow_one] at hh
    simp only [add_mul,one_mul,sum_add_distrib,gaussian_unit]
    exact add_le_add le_rfl ((sum_congr rfl fun _ _ => mul_comm _ _).le.trans hh)
  have he : ∑ p ∈ S, r p * (x p-y p)^2 ≤ d := by
    simp only [S,r,x,y,sum_product,←mul_sum]
    exact hd
  have hh := weighted_variation S r x y (fun p => by unfold r; positivity) hc he
  simp only [S,r,x,y,sum_product,←mul_sum,mul_pow] at hh
  simp only [adaptiveVariation,Resolution.law_eq,Resolution.weight_eq _ hf,probability]
  exact hh


end Squeezing.GraphEnergy.Gaussian.Balance
