import Kpz.Profile.WaveSquareEqualize
import Kpz.Profile.WaveSquareEntryBounds
import Kpz.Profile.WaveSquareAnalyticMean

/-!
# The kernel measured by the physical approximation

A single law for each pair of nonnegative lengths suffices. In the
balanced variable of the Schur equation the relevant law is the one
on the square of side equal to the geometric mean of the lengths.
-/

noncomputable section

open Matrix Filter Metric MeasureTheory
open scoped Topology ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square Square.Disk

namespace Physical

variable {n : ℕ} [NeZero n] {u x t : ℝ} {T : Bool → ℝ}

def distribution (n : ℕ) [NeZero n] (T : Bool → ℝ) :=
  (SquareLaw.exists_of_nonneg n (fun e => max (T e) 0) (fun _ => le_max_right _ _)).choose

theorem actual (n : ℕ) [NeZero n] (hT : ∀ e, 0 ≤ T e) :
    SquareLaw T (distribution n T) := by
  have he := (SquareLaw.exists_of_nonneg n (fun e => max (T e) 0)
    (fun _ => le_max_right _ _)).choose_spec
  change SquareLaw _ (distribution n T) at he
  simpa only [max_eq_left (hT _)] using he

def law (n : ℕ) [NeZero n] (t : ℝ) := distribution n (fun _ => t)

theorem square (n : ℕ) [NeZero n] (ht : 0 ≤ t) :
    SquareLaw (fun _ => t) (law n t) :=
  actual _ (fun _ => ht)

def kernel (n : ℕ) [NeZero n] (t : ℝ) :=
  kernelMean (law n t : Measure (Table n)) (Table.loop 1)

theorem analytic (n : ℕ) [NeZero n] (ht : 0 ≤ t) :
    DifferentiableOn ℂ (kernel n t) nonzero :=
  ((square n ht).local_bound (fun _ => ht)).analytic (square n ht).factored 1

theorem diagonal (n : ℕ) [NeZero n] (ht : 0 ≤ t) (a : ℂ) :
    kernel n t (a,a) = 1 := Disk.diagonal (square n ht).factored _ _

lemma durations (hu : Square.Geometry u x) :
    (fun e => Disk.dilation (Square.scale u x) e ^ 2 * Mesh.length u x e) =
      fun _ => Square.side u x := by
  have hr := hu.lengths.1
  have hl := hr.trans_le hu.lengths.2
  have h₄ : Square.scale u x ^ 4 = Clock.left u x / Clock.right u x := by
    rw [Square.scale,← Real.rpow_mul_natCast (div_pos hl hr).le]
    norm_num
  have h₂ : Square.scale u x ^ 2 * Clock.right u x = Square.side u x := by
    rw [Square.side,← Real.sqrt_sq (show 0 ≤ Square.scale u x ^ 2 * Clock.right u x by positivity)]
    congr 1
    rw [mul_pow,← pow_mul,show (2:ℕ)*2 = 4 from rfl,h₄]
    field_simp
  have hq := zero_lt_one.trans_le hu.scale_bounds.1
  funext e
  cases e
  · change (Square.scale u x)⁻¹ ^ 2 * Clock.left u x = _
    rw [← h₂]
    field_simp at h₄ ⊢
    linear_combination -h₄
  exact h₂

theorem resolution (m : Mesh n u x) (hu : Square.Geometry u x) :
    TendstoLocallyUniformlyOn m.test
      (Circle.anchor (Square.scale u x) (1/4) (kernel n (Square.side u x))) atTop (ball 0 1) := by
  obtain ⟨ν,h,_⟩ := m.distribution
  have hq := zero_lt_one.trans_le hu.scale_bounds.1
  have ht : ∀ e, 0 ≤ Mesh.length u x e := by
    intro e
    cases e
    · exact hu.lengths.1.le.trans hu.lengths.2
    exact hu.lengths.1.le
  have he := h.rebase ht hq
  rw [durations hu] at he
  unfold kernel
  rw [← he.unique (square n hu.side_positive.le),h.kernel_change hq]
  exact m.anchor hq h

end Physical

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
