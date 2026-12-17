import Kpz.ThermalState.BlockContinuation
import Kpz.ThermalState.Window

/-!
# Stationary positive interval representation

A joint choice of the left and right margins of the block through
the first site, followed by independent blocks, realizes every finite
site product in the infinite-volume Gibbs state.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

variable (η : Bond d) (β : ℝ) (S : Scale (Z η β)) {x : Word d}

/-- Given the margins of the marked block, evaluate that block and
start an independent half-line at its right endpoint. -/
def contracted (x : Word d) (p : ℕ × ℕ) :=
  average η β x p.1 (p.1+p.2) * continuation η β (skip x (p.2+1))

theorem norm_contracted (hx : Stops x n) (p : ℕ × ℕ) :
    ‖contracted η β x p‖ ≤ wordBound x n * substringBound x n := by
  rw [contracted, norm_mul]
  exact mul_le_mul ((average_norm _ _ _ _ _).trans (norm_word hx _ _))
    ((norm_continuation η β (hx.skip (p.2+1))).trans (norm_substring hx _ _))
    (norm_nonneg _) (wordBound_nonneg _ _)

theorem joint_summable (hx : Stops x n) :
    Summable (fun p => ((law η β S).joint p:ℂ) * contracted η β x p) := by
  apply Summable.of_norm_bounded
    ((law η β S).joint_mass.summable.mul_right (wordBound x n * substringBound x n))
  intro p
  have hp : 0 ≤ (law η β S).joint p :=
    mul_nonneg (law η β S).cpos.le ((law η β S).wpos _).le
  rw [norm_mul, Complex.norm_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (norm_contracted η β hx p) hp

/-- Expectation obtained by choosing a marked block at a stationary site. -/
def stationary (x : Word d) :=
  ∑' p, ((law η β S).joint p:ℂ) * contracted η β x p

theorem stationary_eq (hx : Stops x n) :
    stationary η β S x = ((law η β S).c:ℂ) * ∑' l, markValue η β S x l := by
  rw [stationary, (joint_summable η β S hx).tsum_prod, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [markValue, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  simp only [Law.joint, Complex.ofReal_mul, contracted, part, mul_assoc]

theorem total_interval (hx : Stops x (n+1)) :
    Tendsto (fun m => total η β S x m (m+(n+m)+1)) atTop
      (𝓝 (((law η β S).c:ℂ) * bulkValue η β (word x 0 (n+1)))) := by
  have ht : Tendsto (fun m : ℕ => m+(n+m)+1) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun m => by dsimp; omega) tendsto_id
  refine (((law η β S).complex_converges.comp ht).mul
    (window_tendsto η β (word x 0 (n+1)))).congr' (Eventually.of_forall fun m => ?_)
  simp only [Function.comp_apply, total, window_eq η β (word x 0 (n+1)) (Nat.add_assoc m n m),
    word_pad hx (by omega : m+(n+1) ≤ m+(n+m)+1)]

theorem total_stationary (hx : Stops x n) (r : ℕ) :
    Tendsto (fun m => total η β S x m (m+(r+m)+1)) atTop
      (𝓝 (((law η β S).c:ℂ) * stationary η β S x)) := by
  let L := law η β S
  have ht : Tendsto (fun m : ℕ => r+m) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun m => by dsimp; omega) tendsto_id
  obtain ⟨_,h⟩ := dominated_triangle
    (f := fun m l => (L.u (m-l):ℂ) * marked η β S x l (r+m))
    (g := fun l => (L.c:ℂ) * ((L.c:ℂ) * markValue η β S x l))
    ((L.survival_summable.mul_right (markBound L x n)).mul_left (L.c+L.K))
    (fun l => mul_nonneg (add_nonneg L.cpos.le L.bound)
      (mul_nonneg (L.survival_nonneg l) (markBound_nonneg _ _ _)))
    (fun m l _ => by
      rw [norm_mul, Complex.norm_of_nonneg (L.upos _).le]
      exact mul_le_mul (L.upper _) (norm_marked η β S hx _ _) (norm_nonneg _)
        (add_nonneg L.cpos.le L.bound))
    (fun l => (L.complex_converges.comp (tendsto_sub_atTop_nat l)).mul
      ((marked_tendsto η β S hx l).comp ht))
  rw [stationary_eq η β S hx, ← tsum_mul_left, ← tsum_mul_left]
  simp_rw [split_product]
  exact h

/-- Every site product in the two-sided Gibbs limit is the contraction
of stationary, independently sampled positive blocks. -/
theorem stationary_word (hx : Stops x (n+1)) :
    bulkValue η β (word x 0 (n+1)) = stationary η β S x := by
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (law η β S).cpos.ne')
  exact tendsto_nhds_unique (total_interval η β S hx) (total_stationary η β S hx n)

theorem stationary_mass (hx : Stops x (n+1)) :
    HasSum (fun p => ((law η β S).joint p:ℂ) * contracted η β x p)
      (bulkValue η β (word x 0 (n+1))) := by
  rw [stationary_word η β S hx]
  exact (joint_summable η β S hx).hasSum

end Kpz.ThermalState.Block
