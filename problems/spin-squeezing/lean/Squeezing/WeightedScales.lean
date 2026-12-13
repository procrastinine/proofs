module

public import Squeezing.WeightedFilters

@[expose] public section

/-!
# The total mass of a geometric sequence of tests
-/

noncomputable section
namespace Squeezing.WeightedTorque
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
variable {N : ℕ} {σ L R A B G T D : Op N} {x s t b z C K : ℝ}


variable {S : ℝ}

def step (S : ℝ) (j : ℕ) := S*2^j

theorem step_zero (S : ℝ) : step S 0 = S := by simp [step]

theorem step_next (S : ℝ) (j : ℕ) : step S (j+1) = 2 * step S j := by
  unfold step
  ring

theorem step_ge (hS : 0 < S) (j : ℕ) : S ≤ step S j :=
  le_mul_of_one_le_right hS.le (one_le_pow₀ (by norm_num))

theorem step_pos (hS : 0 < S) (j : ℕ) : 0 < step S j := hS.trans_le (step_ge hS _)

theorem last_step (hS : 0 < S) (x : ℝ) :
    ∃ m : ℕ, x ≤ step S m ∧ step S m ≤ 2*(S+|x|) := by
  rcases le_or_gt x S with h|h
  · exact ⟨0,by rwa [step_zero],by rw [step_zero];linarith only [hS,abs_nonneg x]⟩
  obtain ⟨n,hl,hu⟩ := exists_nat_pow_near (one_le_div hS |>.mpr h.le) (by norm_num : (1:ℝ)<2)
  refine ⟨n+1,?_,?_⟩
  · rw [step,mul_comm]
    exact ((div_lt_iff₀ hS).mp hu).le
  rw [step_next,step]
  linarith only [(le_div_iff₀ hS).mp hl,le_abs_self x,hS]

theorem step_sum (hS : 0 < S) (m : ℕ) :
    ∑ j ∈ Finset.range m, step S j ≤ step S m := by
  have hh := Finset.sum_range_sub (step S) m
  have he (i) : step S (i+1) - step S i = step S i := by rw [step_next];ring
  simp_rw [he] at hh
  rw [hh,step_zero]
  exact sub_le_self _ hS.le

theorem inverse_sum (hS : 0 < S) (m : ℕ) :
    ∑ j ∈ Finset.range m, 1/step S j ≤ 2/S := by
  have he (i) : 2/step S i - 2/step S (i+1) = 1/step S i := by
    rw [step_next]
    have hp := step_pos hS i
    field_simp
    ring
  have hh := Finset.sum_range_sub' (fun j => 2/step S j) m
  simp_rw [he] at hh
  rw [hh,step_zero]
  exact sub_le_self _ (div_nonneg (by norm_num) (step_pos hS _).le)

theorem mass_sum (hS : 0 < S) (m : ℕ) (x : ℝ) :
    0 ≤ ∑ j ∈ Finset.range m, mass (step S j) x ∧
    ∑ j ∈ Finset.range m, mass (step S j) x ≤ 8*|x| := by
  refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (by have := step_pos hS j;positivity)
    (high_unit (step_pos hS _) x).1,?_⟩
  have he (j) : mass (step S j) x ≤
      8*(envelope (step S (j+1)) x - envelope (step S j) x) := by
    rw [step_next]
    exact mass_step (step_pos hS _) _
  refine (Finset.sum_le_sum (s:=Finset.range m) (fun i _ => he i)).trans ?_
  rw [←Finset.mul_sum,Finset.sum_range_sub (fun j => envelope (step S j) x),step_zero]
  have hv : 0 ≤ envelope S x := by unfold envelope;positivity
  linarith only [envelope_bound (step_pos hS m) x,hv]

theorem response_sum (hS : 0 < S) (m : ℕ) (hx : |x| ≤ step S m) :
    x^2/2 - S^2 ≤ ∑ j ∈ Finset.range m, response (step S j) x := by
  have he (j) : lower (step S (j+1)) x - lower (step S j) x ≤ response (step S j) x := by
    rw [step_next]
    exact response_step (step_pos hS _) _
  refine le_trans ?_ (Finset.sum_le_sum (s:=Finset.range m) (fun j _ => he j))
  rw [Finset.sum_range_sub (fun j => lower (step S j) x),step_zero]
  exact sub_le_sub (lower_end (step_pos hS _) hx) (lower_start hS _)

end Squeezing.WeightedTorque
