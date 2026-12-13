module

public import Squeezing.GraphEnergyRadialTaylor

@[expose] public section

/-!
# Replacing a transition function by a function of the initial energy
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open MeanField HybridGibbs Sharp
variable {P : Mat N} {u v c m : ℝ}
  {b : OrthonormalBasis ι ℂ (Space N)} {g : ι → ℝ}

variable [Nonempty ι] {F D : ℝ → ℝ}

theorem replace_row (hk : Kernel F D) (hn : 0 < N)
    (b : OrthonormalBasis ι ℂ (Space N)) (g : ι → ℝ) (u : ℝ) (i : ι) :
    |(∑ j, transition b g i j * extend F D (gap g i j ^ 2)) -
      N/4 * law g (-1) i * extend F D (target N u g i)| ≤
      (∑ j, transition b g i j * (gap g i j ^ 2 - target N u g i)^2) +
        |(∑ j, transition b g i j * gap g i j^2) - u * law g (-1) i * g i| := by
  let t := target N u g i
  let r := fun j => extend F D (gap g i j^2) - extend F D t -
    (gap g i j^2 - t)*tangent D t
  have hh : |∑ j, transition b g i j * r j| ≤
      ∑ j, transition b g i j * (gap g i j^2-t)^2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul,abs_of_nonneg (transition_nn b g i j)]
    exact mul_le_mul_of_nonneg_left (hk.taylor (sq_nonneg _) t) (transition_nn b g i j)
  have ht : (∑ j, transition b g i j) * t = u * law g (-1) i * g i := by
    rw [outgoing]
    unfold t target
    field_simp
  have he : (∑ j, transition b g i j * extend F D (gap g i j^2)) -
      N/4 * law g (-1) i * extend F D t =
      (∑ j, transition b g i j * r j) +
      ((∑ j, transition b g i j * gap g i j^2) - u * law g (-1) i * g i) * tangent D t := by
    rw [←ht,←outgoing]
    simp only [r,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,←mul_assoc]
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add hh ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hk.tangent_bound _)

def kernelCost (u v c : ℝ) := fourthCost u v c + u^2*(allowance u v c + 1/2)

theorem StaticEstimate.replace_total (hk : Kernel F D) {R : ℝ} (e : StaticEstimate P u v c b g R) :
    ∑ i, |(∑ j, transition b g i j * extend F D (gap g i j^2)) -
      N/4 * law g (-1) i * extend F D (target N u g i)| ≤ kernelCost u v c * R := by
  have hn := e.size
  refine (Finset.sum_le_sum fun i _ => replace_row hk hn b g u i).trans ?_
  rw [Finset.sum_add_distrib,kernelCost,add_mul,mul_assoc (u^2)]
  exact add_le_add (e.fourth) (e.second_total)

theorem StaticEstimate.replace_test (hk : Kernel F D) {R : ℝ} (e : StaticEstimate P u v c b g R)
    {f : ι → ℝ} {L : ℝ} (hf : ∀ i, |f i| ≤ L) :
    |(∑ i, ∑ j, transition b g i j * F (gap g i j / 2) * f i) -
      N/4 * ∑ i, law g (-1) i * extend F D (target N u g i) * f i| ≤
        kernelCost u v c * R * L := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hh := (bounded_test hf).trans (mul_le_mul_of_nonneg_right
    (e.replace_total hk) ((abs_nonneg _).trans (hf i)))
  simpa only [sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum,mul_assoc,
    hk.extend_square] using hh


end Squeezing.GraphEnergy.Radial
