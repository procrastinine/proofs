module

public import Quench.Fields.SpinEquation
public import Mathlib.Tactic.IntervalCases

/-!
# The action at a shifted power

These identities identify the stencils of the four-spin equation with
the cleared first-order differential operators for the successive modes.
-/

@[expose] public section
noncomputable section
namespace Quench.Virasoro.SpinEquation

def shift (f : ℕ → ℂ) (j : ℕ) : ℂ := f (j+1)
def compl (f : ℕ → ℂ) (j : ℕ) : ℂ := f j - f (j+1)
def euler (x : ℂ) (f : ℕ → ℂ) (j : ℕ) : ℂ :=
  (x-j) * f j - (x-(j+1)) * f (j+1)

theorem second_eq (x : ℂ) (f : ℕ → ℂ) :
    second x f = euler x (euler x f) 0 -
      (7 * euler x f 0 - 9 * euler x f 1)/15 - 8/225 * f 0 := by
  norm_num [second, euler]
  ring

/-- Before clearing, the two derivatives in the Ward identity act at
u=1-z and v=-z. Factoring z^n and (-1)^n(1-z)^n respectively gives
the two terms below. -/
def ward (n d : ℕ) (x : ℂ) (f : ℕ → ℂ) (j : ℕ) : ℂ :=
  (shift^[n] (fun k => euler x f k + ((n:ℂ)+1)/15*f k +
     ((d:ℂ)-2/15) * shift f k)) j +
  (-1:ℂ)^n * (compl^[n] (fun k => -euler x f k + ((n:ℂ)+1)/15*f k +
     ((d:ℂ)-2/15) * compl f k)) j

set_option maxHeartbeats 1200000 in
theorem step_eq (n d : ℕ) (x : ℂ) (f : ℕ → ℂ) (hn : 1 ≤ n) (h : n ≤ 6) :
    step n d x f = ward n d x f := by
  funext j
  interval_cases n <;>
    norm_num [step, ward, Finset.sum_range_succ, Function.iterate_succ_apply',
      Nat.choose, euler, shift, compl, Nat.add_assoc] <;> ring

end Quench.Virasoro.SpinEquation
