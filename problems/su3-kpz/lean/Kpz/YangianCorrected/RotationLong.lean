import Kpz.YangianCorrected.RotationSweep

/-!
# The spin rotation on a block with arbitrary severed edges

On a sufficiently small fixed disc the error is of order one over
the spin size, times the squared length and an exponential whose
rate tends to zero with the radius.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected
open Axis

namespace Cartesian.Family

variable {ι α : Type} [Fintype α] [DecidableEq α]
variable {F : Family ι (Mat α)} {t : Finset ι} {m l k n L r p s : ℕ} {K : ℝ}

open Kpz.Yangian.Corrected.Symmetric
open Kpz.Yangian.Corrected.Symmetric.Rotation hiding Bounded
variable [Nonempty α] {b : ℝ} {z : ℂ}

namespace Intervals

variable (U : F.Intervals t L K p s) (hb : Disc (budget L K) b) (hz : ‖z‖ < b)
  {j d : ℕ}

def incrementCost (L : ℕ) (K : ℝ) (z : ℂ) (N : ℕ) :=
  1640 * (2*geo L K z N)^4 * (N:ℝ) * (fieldCost L K)^2

lemma truncated_spin (h : F.Tested t r) (o : ℕ → ℕ) (hl : l ≤ n) :
    Conserves ((U.unitAt hb hz (max l (n-o n)) n)⁻¹ * U.sweepAt hb hz o l n)
      (jointAux α s) (F.field s l n) := by
  have h₁ := U.unit_extends hb hz h (l:=l) (m:=max l (n-o n)) (k:=n)
    (by omega) (by omega) le_rfl
  rw [Conserves,act_mul,show act _ _ = _ from h₁.swap]
  exact U.sweep_spin hb hz h o hl

lemma truncated_next (h : F.Tested t r) (o : ℕ → ℕ) (hl : l ≤ n) :
    act ((U.unitAt hb hz (max l (n-o n)) n)⁻¹ * U.sweepAt hb hz o l n) (F.siteField s n)
      = F.siteField s n := by
  have he := U.unit_fixed hb hz h (show n < max l (n-o n) ∨ n ≤ n by omega)
  rw [act_mul]
  conv_lhs => rw [← he,← act_mul (U.unitAt hb hz (max l (n-o n)) n) _,mul_inv_cancel,act_one]
  exact U.sweep_fixed hb hz h o hl (.inr le_rfl)

set_option maxHeartbeats 500000 in
theorem sweep_increment (h : F.Tested t r) (hw : F.Windows t L K)
    (hs : 0 < s) (hp : 0 < p) (o : ℕ → ℕ) (ho : o n+1 ≤ L)
    (hz' : ‖z‖ ≤ b/2) (hl : l ≤ n) {N : ℕ} (hn : n-l < N) :
    ‖discrepancy s (jointAux α s) (F.field s l (n+1)) (U.sweepAt hb hz o l (n+1)) z‖ ≤
      ‖discrepancy s (jointAux α s) (F.field s l n) (U.sweepAt hb hz o l n) z‖ +
        incrementCost L K z N / s := by
  have hc := zero_le_one.trans (fieldCost_one L K)
  have hg : 1 ≤ 2*geo L K z N := by linarith [geo_one L K z N]
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hY : ‖F.field s l n‖ ≤ (N:ℝ)*fieldCost L K :=
    (hw.field_bound (by omega) _ _ _).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hn.le) hc)
  rw [U.sweep_step hb hz o hl,F.field_succ _ hl]
  have h₁ := U.unit_discrepancy hb hz h hw hp (m:=max l (n-o n)) (n:=n+1)
    (by omega) (by omega) hz'
  rw [F.field_succ _ (by omega : max l (n-o n) ≤ n)] at h₁
  exact compose_bound hs hg hc hn' (U.truncated_bounded hb hz o hl hn.le)
    (U.truncated_spin hb hz h o hl) (U.truncated_next hb hz h o hl)
    (normal_aux_norm α hs) hY (hw.one_field (by omega) s n)
    (by linarith [hb.small])
    (U.unit_discrepancy hb hz h hw hp (by omega) (by omega) hz') h₁

theorem sweep_error (h : F.Tested t r) (hw : F.Windows t L K)
    (hs : 0 < s) (hp : 0 < p) (o : ℕ → ℕ) (ho : ∀ j, o j+1 ≤ L)
    (hz' : ‖z‖ ≤ b/2) (hl : l ≤ n) {N : ℕ} (hn : n-l ≤ N) :
    ‖discrepancy s (jointAux α s) (F.field s l n) (U.sweepAt hb hz o l n) z‖ ≤
      (↑(n-l:ℕ):ℝ) * (incrementCost L K z N / s) := by
  induction n,hl using Nat.le_induction with
  | base =>
    rw [sweep_empty,field_empty,discrepancy_one,norm_zero,Nat.sub_self,
      Nat.cast_zero,zero_mul]
  | succ n hl ih =>
    refine (U.sweep_increment hb hz h hw hs hp o (ho n) hz' hl
      (show n-l < N by omega)).trans ?_
    rw [show n+1-l = n-l+1 by omega,Nat.cast_add_one,add_mul,one_mul]
    exact add_le_add (ih (by omega)) le_rfl

theorem rotation (h : F.Tested t r) (hw : F.Windows t L K)
    (hs : 0 < s) (hp : 0 < p) (o : ℕ → ℕ) (ho : ∀ j, o j+1 ≤ L)
    (hz' : ‖z‖ ≤ b/2) (hl : l ≤ n) :
    let N : ℝ := ↑(n-l:ℕ)
    let V := U.sweepAt hb hz o l n
    let T := jointAux α s
    let X := F.field s l n
    ‖scalarFactor (cas s) z • (T - act V T) + leading (normal s T) X z‖ ≤
      26240 * (fieldCost L K)^2 * N^2 *
        Real.exp (16*growthRate (budget L K)*‖z‖*N) / s := by
  refine (U.sweep_error hb hz h hw hs hp o ho hz' hl le_rfl).trans_eq ?_
  dsimp only [incrementCost,geo]
  rw [mul_pow,← Real.exp_nat_mul]
  push_cast
  rw [show 4 * (4*growthRate (budget L K)*‖z‖*(↑(n-l:ℕ):ℝ)) =
      16*growthRate (budget L K)*‖z‖*(↑(n-l:ℕ):ℝ) by ring]
  ring

end Intervals

end Cartesian.Family
end Kpz.Yangian.Corrected

