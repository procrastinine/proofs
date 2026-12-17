import Kpz.ThermalRegister.CurrentSuffixLimit

/-!
# The final partial block and the renewal recursion

The first block can be longer than the suffix being observed.
In that case the channel sees the initial marginal of the block.
The sum of these partial-block sources is bounded by the mean
block length times the norm of the initial register observable.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable [NeZero d] {η : Bond d} {h : Two d} {σ β : ℝ} {v y : Fin N → ℝ}

variable [Nonempty α] (η : Bond d) (β : ℝ) (L : Law) (R : Gate α d) (Q : Mat α)

def piece (j n : ℕ) := contract (marginal 0 n (state η β j)) (registerSweep R Q n)

def incoming (n : ℕ) := ∑' j, (L.w (j+n):ℂ) • piece η β R Q (j+n) n

theorem piece_bound (j n : ℕ) (hj : n ≤ j+1) : ‖piece η β R Q j n‖ ≤ ‖Q‖ :=
  (contract_norm (marginal_nonnegative (state_positive η β j) (by omega))
    (marginal_normalized (state_normalized η β j) (by omega)) _).trans (norm_spin _ _ _)

omit [Nonempty α] [NeZero d] in
lemma tail_mass (n : ℕ) : HasSum (fun j => L.w (j+n)) (L.survival n) := by
  simpa only [Nat.add_comm n] using L.survival_mass n

omit [Nonempty α] [NeZero d] in
lemma length_mass : HasSum L.survival L.c⁻¹ := by
  refine L.survival_summable.hasSum_iff.mpr ?_
  exact mul_left_cancel₀ L.cpos.ne' (L.survival_norm.trans (mul_inv_cancel₀ L.cpos.ne').symm)

lemma incoming_term (j n : ℕ) :
    ‖(L.w (j+n):ℂ) • piece η β R Q (j+n) n‖ ≤ L.w (j+n) * ‖Q‖ := by
  rw [norm_smul,Complex.norm_of_nonneg (L.wpos _).le]
  exact mul_le_mul_of_nonneg_left (piece_bound η β R Q _ _ (by omega)) (L.wpos _).le

theorem incoming_sum (n : ℕ) :
    HasSum (fun j => (L.w (j+n):ℂ) • piece η β R Q (j+n) n) (incoming η β L R Q n) :=
  (Summable.of_norm_bounded ((tail_mass L n).summable.mul_right ‖Q‖)
    (fun j => incoming_term η β L R Q j n)).hasSum

theorem incoming_norm (n : ℕ) : ‖incoming η β L R Q n‖ ≤ L.survival n * ‖Q‖ :=
  (incoming_sum η β L R Q n).norm_le_of_bounded ((tail_mass L n).mul_right ‖Q‖)
    (fun j => incoming_term η β L R Q j n)

theorem incoming_bound :
    Summable (fun n => ‖incoming η β L R Q n‖) ∧
      ∑' n, ‖incoming η β L R Q n‖ ≤ L.c⁻¹ * ‖Q‖ := by
  have hs := (length_mass L).mul_right ‖Q‖
  have hb := incoming_norm η β L R Q
  have h := hs.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  exact ⟨h,(h.tsum_le_tsum hb hs.summable).trans_eq hs.tsum_eq⟩

variable (S : Scale (Z η β))

theorem suffix_recursion (n : ℕ) :
    suffix η β R Q n = incoming η β (law η β S) R Q n +
      ∑ j ∈ range (n+1), ((law η β S).physicalWeight (n-j):ℂ) •
        channel R.Ug (state η β (n-j-1)) (suffix η β R Q j) := by
  have mass := conditioned_sum η β R Q S n
  have ht := mass.summable.sum_add_tsum_nat_add n
  rw [← mass.tsum_eq,← ht,add_comm]
  refine congrArg₂ (· + ·) (tsum_congr fun j => ?_) ?_
  · rw [conditioned_prefix η β R Q (by omega)]
    rfl
  · conv_rhs => rw [← sum_range_reflect,sum_range_succ']
    rw [Nat.add_sub_cancel,Nat.sub_zero,Nat.sub_self,Law.physicalWeight,
      Complex.ofReal_zero,zero_smul,add_zero]
    refine sum_congr rfl fun j hj => ?_
    have h := mem_range.mp hj
    rw [show n-(n-(j+1)) = j+1 by omega,Law.physicalWeight,Nat.add_sub_cancel,
      show n-(j+1) = n-j-1 by omega]
    have he := conditioned_full η β R Q j (n-j-1)
    rw [show j+1+(n-j-1) = n by omega] at he
    rw [he]

end Kpz.ThermalRegister.Response

