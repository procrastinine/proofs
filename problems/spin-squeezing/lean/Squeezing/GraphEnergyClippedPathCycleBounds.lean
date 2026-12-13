module

public import Squeezing.GraphEnergyClippedPathUpper
public import Squeezing.GraphEnergyClippedPathCycle

@[expose] public section

/-!
# Transverse bond bounds at every length on the cycle

Each bond occurs once for every position inside the sliding interval,
so the coefficient of the singlet cost remains quadratic in its length.
For the upper bound we use the exact occupation count on the whole cycle.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture
open scoped ComplexConjugate InnerProductSpace

namespace Path
variable {N r : ℕ} {v : Space N} {i j : Fin N} {y z : ℝ}


variable [NeZero N]

theorem cycle_lower (h : y^2+z^2=1) (hv : ‖v‖ = 1) (hr : 0 < r) (hn : r < N) :
    -cycleBonds v y z ≤ (N:ℝ)/r + 2*r*(r+1)*cycleEnergy v := by
  have he := sum_le_sum (s := univ) fun i _ => lower (window hn i) h hv
  rw [sum_neg_distrib,window_bonds,sum_add_distrib,←mul_sum,window_energy,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at he
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  apply (mul_le_mul_iff_right₀ hr').mp
  rw [mul_add, mul_div_cancel₀ _ hr'.ne']
  linarith only [he]

theorem cycle_pair (h : y^2+z^2=1) (hn : 1 < N) (v : Space N) :
    cycleBonds v y z + cycleBonds v (-z) y ≤ expval (Radius.number N) v := by
  have hn' : (1 : Fin N).val = 1 := Nat.mod_eq_of_lt hn
  have hz : (1:Fin N) ≠ 0 := Fin.ne_of_val_ne (by rw [hn',Fin.val_zero];decide)
  have hi (i : Fin N) : i ≠ i+1 := fun he =>
    hz (add_left_cancel (show i+1=i+0 from he.symm.trans (add_zero _).symm))
  rw [cycleBonds,cycleBonds,←sum_add_distrib]
  refine (sum_le_sum (s := univ) (fun i _ => pair_upper h (hi i) v)).trans ?_
  have hh : ∑ i : Fin N, expval (Radius.occ (i+1)) v = ∑ i, expval (Radius.occ i) v :=
    Equiv.sum_comp (Equiv.addRight 1) (fun i => expval (Radius.occ i) v)
  rw [←sum_div,sum_add_distrib,hh,Radius.number,eval_sum]
  linarith

theorem cycle_bounds (h : y^2+z^2=1) (hv : ‖v‖=1) (hr : 0 < r) (hn : r < N) :
    -cycleBonds v y z ≤ (N:ℝ)/r + 2*r*(r+1)*cycleEnergy v ∧
    |cycleBonds v y z| ≤ (N:ℝ)/r + 2*r*(r+1)*cycleEnergy v + expval (Radius.number N) v := by
  have hl := cycle_lower h hv hr hn
  refine ⟨hl,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [hl,Radius.number_nn v]
  have hz : (-z)^2 + y^2 = 1 := by linarith only [h]
  linarith only [cycle_lower hz hv hr hn,cycle_pair h (show 1 < N by omega) v]

end Path

end Squeezing.GraphEnergy.Clipped
