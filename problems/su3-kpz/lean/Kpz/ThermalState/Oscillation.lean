import Kpz.ThermalState.TransferSplit

/-!
# Exponential contraction along a chain of cuts

Induction on the distance between observations gives a uniform bound
on the effect of changing a normalized positive test on the left.
The first few distances use only the norm bound on the midpoint
pairing. Each subsequent transfer restores the same inductive estimate
by the weighted contraction inequality.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

/-- Removing a prefix leaves the next member of the same family. -/
structure Cuts (H : ℕ → Obs d n) (β M : ℝ) : Prop where
  herm : ∀ k, (H k)ᴴ = H k
  cut : ∀ k p, k < p → p < n → Nonempty (LocalCut p (H k) (H p) β M)

namespace Buffer

variable {M β : ℝ} (B : Buffer M) {H : ℕ → Obs d n} (U : Cuts H β M)
  {a b k : ℕ} {W A A' : Obs d n}

include U

private theorem near (hA : LeftTest (H k) β M a A) (hA' : LeftTest (H k) β M a A')
    (W : Obs d n) {g : ℕ} (hg : g ≤ 2 * B.s) :
    ‖midpoint (H k) β (A-A') W‖ * B.q^g ≤ B.amplitude * ‖W‖ := by
  have hp := B.qpos
  have hm := testBound_pos B.one_le
  have hx : ‖A-A'‖ ≤ 2 * testBound M := by
    rw [two_mul]
    exact norm_sub_le_of_le hA.bounded hA'.bounded
  rw [amplitude, mul_right_comm (2 * testBound M) _ ‖W‖]
  exact mul_le_mul ((norm_midpoint _ _ _ _ (U.herm _)).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))
    (pow_le_pow_right₀ B.rate.le hg) (by positivity) (by positivity)

private theorem distance_induction (hw : After b W) (hb : b ≤ n) (g : ℕ)
    (hgap : b-a = g) (hk : k ≤ a)
    (hA : LeftTest (H k) β M a A) (hA' : LeftTest (H k) β M a A') :
    ‖midpoint (H k) β (A-A') W‖ * B.q^g ≤ B.amplitude * ‖W‖ := by
  induction g using Nat.strong_induction_on generalizing a k A A' with
  | ind g ih =>
    by_cases hs : g ≤ 2 * B.s
    · exact B.near U hA hA' W hs
    have hp := B.positive
    have hq := B.qpos
    let p := a+B.s
    have hkp : k < p := by unfold p; omega
    have hpb : p < b := by unfold p; omega
    obtain ⟨V⟩ := U.cut k p hkp (hpb.trans_le hb)
    refine B.step V hA hA' (hw.weaken hpb.le) rfl (by omega)
      (mul_nonneg B.amplitude_pos.le (norm_nonneg _)) ?_
    intro r X Y hx hy
    have hlt : b-(p+r) < g := by omega
    have hbound := ih _ hlt (a := p+r) (k := p) rfl (Nat.le_add_right p r) hx hy
    have hpow : B.q^g ≤ B.q^(b-(p+r)) * B.q^(B.s+r) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ B.rate.le (by unfold p; omega)
    refine (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbound (pow_nonneg hq.le _)

/-- Exponential loss of sensitivity to a change in the left test. -/
theorem oscillation (hw : After b W) (hb : b ≤ n) (hk : k ≤ a)
    (hA : LeftTest (H k) β M a A) (hA' : LeftTest (H k) β M a A') :
    ‖midpoint (H k) β (A-A') W‖ * B.q^(b-a) ≤ B.amplitude * ‖W‖ :=
  B.distance_induction U hw hb _ rfl hk hA hA'

end Buffer
end Kpz.ThermalState
