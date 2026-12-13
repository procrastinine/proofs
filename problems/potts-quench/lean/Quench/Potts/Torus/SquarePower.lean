module

public import Quench.Potts.ShorteningCost

/-!
# Power cost for a block of any side length

After the bulk term has been removed, the mean-square spin on a
rectangular torus is controlled by its counterpart on a torus the
size of the observation block. The exponent depends only on the
leading vacuum correction, independently of the spin function.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus

open Real Filter Topology

variable {C : Type*} [Fintype C] [DecidableEq C]
  {n m j : ℕ} {l d ζ : ℝ} {P : Bulk l}

/-- Unnormalized second moment of the mean spin on a j by j block,
with the scalar bulk term removed from both directions. -/
def moment (P : Bulk l) (f : C → ℝ) (n m j : ℕ) :=
  if h : n = 0 then 0
  else
    let : NeZero n := ⟨h⟩
    blockSum (scale P) (bond l) f n m j

def meanSpin (P : Bulk l) (f : C → ℝ) (n : ℕ) := moment P f n n n

theorem moment_eq [NeZero n] (P : Bulk l) (f : C → ℝ) :
    moment P f n m j = blockSum (scale P) (bond l) f n m j :=
  dite_eq_right (NeZero.ne n)

theorem meanSpin_eq [NeZero n] (P : Bulk l) (f : C → ℝ) :
    meanSpin P f n = susceptibility (scale P) (bond l) f n n := by
  rw [meanSpin,moment_eq,block_full]

theorem moment_swap (P : Bulk l) (f : C → ℝ) (hj : 0 < j) (hn : j ≤ n) (hm : j ≤ m) :
    moment P f n m j = moment P f m n j := by
  let : NeZero n := ⟨(hj.trans_le hn).ne'⟩
  let : NeZero m := ⟨(hj.trans_le hm).ne'⟩
  rw [moment_eq,moment_eq,block_swap _ _ _ hn hm]

variable [Nonempty C] (D : Calibrated C P)

include D

theorem moment_nonneg (f : C → ℝ) (n m j : ℕ) : 0 ≤ moment P f n m j := by
  unfold moment
  split
  · exact le_rfl
  · rename_i h
    let : NeZero n := ⟨h⟩
    exact block_nonneg _ (bond_dual D) _ n m j

theorem meanSpin_nonneg (f : C → ℝ) (n : ℕ) : 0 ≤ meanSpin P f n :=
  moment_nonneg D f n n n

theorem moment_jensen (f : C → ℝ) (hj : 0 < j) (hn : j ≤ n) :
    meanSpin P f n ≤ moment P f n n j := by
  let : NeZero n := ⟨(hj.trans_le hn).ne'⟩
  let : NeZero j := ⟨hj.ne'⟩
  rw [meanSpin_eq,moment_eq]
  exact jensen _ (bond_dual D) (bond_pos D.ang D.acute) f hn

theorem moment_step (f : C → ℝ) (hj : 0 < j) (hn : j ≤ n) :
    moment P f (n+1) (n+1) j ≤
      growth C P (n+1) * growth C P n * moment P f n n j := by
  let : NeZero n := ⟨(hj.trans_le hn).ne'⟩
  rw [moment_eq,moment_eq]
  have hs := shorten_square (ringVacuum C (n+1)) (ringVacuum C n)
    (scale P) (bond_dual D) (bond_pos D.ang D.acute) f hn (Nat.le_succ n)
  rw [Nat.add_sub_cancel_left,pow_one] at hs
  exact hs

theorem moment_power (hz : 0 ≤ ζ) (hd : 2*d < ζ)
    (h : Tendsto (fun n : ℕ => -(n:ℝ) * (ringVacuum C n).line.rate P) atTop (𝓝 d)) :
    ∃ W : ℝ, 0 < W ∧ ∀ (f : C → ℝ) (j n : ℕ), 0 < j → j ≤ n →
      moment P f n n j ≤ W * ((n:ℝ)/j)^ζ * meanSpin P f j := by
  have hu (n : ℕ) (hn : 0 < n) : growth C P n ≤ exp (penalty C) := by
    have ht := growth_upper D hn 1
    rw [pow_one, Nat.cast_one,mul_one] at ht
    exact ht.trans (exp_le_exp.mpr (div_le_self (penalty_nonneg C) (by exact_mod_cast hn)))
  obtain ⟨W,hw,hW⟩ := Shortening.power_bound (penalty_nonneg C) hz hd
    (growth_pos D) hu (growth_limit D h)
  exact ⟨W,hw,fun f j n hj hn => hW j n hj hn (fun k => moment P f k k j)
    (meanSpin_nonneg D f j) (fun _ => moment_step D f hj)⟩

theorem moment_shorten (f : C → ℝ) (hj : 0 < j) (hn : j ≤ n) (hm : n ≤ m) :
    moment P f n m j ≤ exp (penalty C * m / n) * moment P f n n j := by
  have hs := hj.trans_le hn
  let : NeZero n := ⟨hs.ne'⟩
  have h₁ := moment_nonneg D f n n j
  rw [moment_eq] at h₁
  rw [moment_eq,moment_eq]
  refine (shorten_time (ringVacuum C n) _ (bond_dual D)
    (bond_pos D.ang D.acute) f hn hm).trans (mul_le_mul_of_nonneg_right ?_ h₁)
  refine (growth_upper D hs (m-n)).trans (exp_le_exp.mpr ?_)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.sub_le _ _)) (penalty_nonneg C)) (Nat.cast_nonneg _)

theorem moment_rectangle (f : C → ℝ) (hj : 0 < j) (hn : j ≤ n) (hm : j ≤ m) :
    moment P f n m j ≤
      exp (penalty C * (max n m : ℕ) / (min n m : ℕ)) *
        moment P f (min n m) (min n m) j := by
  rcases le_total n m with h|h
  · rw [min_eq_left h, max_eq_right h]
    exact moment_shorten D f hj hn h
  rw [moment_swap _ f hj hn hm, min_eq_right h, max_eq_left h]
  exact moment_shorten D f hj hm h

end Quench.Potts.SpinTorus
