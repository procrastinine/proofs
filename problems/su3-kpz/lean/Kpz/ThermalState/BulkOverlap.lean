import Kpz.ThermalState.CurrentPiece

/-!
# The ordinary current overlap on the infinite line

Take the thermodynamic limit for each fixed ordered charge before
increasing its size. Comparing each pair of spin insertions to the
free expectation costs an exponentially small amount. The quadratic
number of pairs leaves an error tending to zero, so the infinite
state gives the same answer as the free intervals.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] {η : Bond d} {h : Two d} {σ : ℝ}

open Kpz.Rows
variable {β M : ℝ} {v y : Fin N → ℝ}

/-- The current followed by the ordered charge on a symmetric interval,
evaluated in the state on the infinite line. -/
def bulkOverlap (V : Rep G (Fin d)) (η : Bond d) (v : Fin N → ℝ) (β : ℝ) (n : ℕ) :=
  bulkValue η β (chainJ η (V.act v) n * chainY V v n)

theorem current_expand (V : Rep G (Fin d)) (η : Bond d) (v : Fin N → ℝ) (n : ℕ) :
    chainJ η (V.act v) n * chainY V v n =
    -Complex.I • ∑ a, ∑ j : Fin (edges n+1), ∑ i ∈ Iio j,
      currentPiece η (V.act v) (adM (V.T a) (V.act v)) (V.T a) n i j := by
  simp only [chainY, ordered, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum, currentPiece]

theorem current_window (V : Rep G (Fin d)) (η : Bond d) (v : Fin N → ℝ) (β : ℝ) (n l : ℕ) :
    openWindow η β (chainJ η (V.act v) n * chainY V v n) l l =
    -Complex.I * ∑ a, ∑ j : Fin (edges n+1), ∑ i ∈ Iio j,
      gibbs (chainH η (n+l)) β
        (currentPiece η (V.act v) (adM (V.T a) (V.act v)) (V.T a)
          (n+l) (pushSite l i) (pushSite l j)) := by
  rw [window_eq η β _ (by unfold edges; omega : l+edges n+l = edges (n+l)),
    current_expand]
  simp only [map_smul, map_sum, pad_currentPiece, gibbs_smul, gibbs_sum, chainH]

namespace Buffer
variable (B : Buffer M)

/-- Error coefficient for one generator. -/
def currentCost (η : Bond d) (V : Rep G (Fin d)) (v : Fin N → ℝ) (a : Fin N) :=
  B.q * ((2 * B.coeff + 2 * B.change) *
    pieceSize η (V.act v) (adM (V.T a) (V.act v)) (V.T a))

theorem currentCost_nonneg (η : Bond d) (V : Rep G (Fin d)) (v : Fin N → ℝ) (a : Fin N) :
    0 ≤ B.currentCost η V v a := by
  have hq := B.qpos
  have hc := B.coeff_pos
  have hd := B.change_pos
  exact mul_nonneg hq.le (mul_nonneg (by positivity) (pieceSize_nonneg _ _ _ _))

end Buffer

variable (he : η.h = toCfg h) (hi : Invariant V h)
include he hi

theorem current_window_bound (B : Buffer M) (hβ : correctionBound η β ≤ M)
    (v : Fin N → ℝ) (n l : ℕ) :
    ‖chainOverlap V η v β n - openWindow η β (chainJ η (V.act v) n * chainY V v n) l l‖ ≤
      ((edges n+1:ℕ):ℝ)^2 * ((∑ a, B.currentCost η V v a) * B.rho^n) := by
  have hh := B.coeff_pos
  have hc := B.change_pos
  have hr := B.rho_pos
  rw [current_window, chainOverlap, current_expand, gibbs_smul]
  simp only [gibbs_sum, ← mul_sub, ← sum_sub_distrib]
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul, sum_mul, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun a _ => ?_
  have hp : ZeroSpin η β (adM (V.T a) (V.act v)) :=
    fun _ i => gibbs_loc_ad 0 i β _ _ (invariant_conserves_basis he hi a)
  have hq : ZeroSpin η β (V.T a) := fun _ i => gibbs_loc_basis he hi 0 i a β
  have hk := B.currentCost_nonneg η V v a
  rw [sq, mul_assoc]
  refine norm_box_sum _ (by positivity) fun j _ => norm_box_sum _ (by positivity) fun i _ => ?_
  exact B.unweight (mul_nonneg (by positivity) (pieceSize_nonneg _ _ _ _))
    (piece_compare B hβ (fun m => gibbs_chainJ he hi v m β) hp hq n l i j)

theorem free_bulk_overlap (B : Buffer M) (hβ : correctionBound η β ≤ M)
    (v : Fin N → ℝ) (n : ℕ) :
    ‖chainOverlap V η v β n - bulkOverlap V η v β n‖ ≤
      ((edges n+1:ℕ):ℝ)^2 * ((∑ a, B.currentCost η V v a) * B.rho^n) :=
  le_of_tendsto ((tendsto_const_nhds (x := chainOverlap V η v β n)).sub
    (window_tendsto η β (chainJ η (V.act v) n * chainY V v n))).norm
      (Eventually.of_forall (current_window_bound he hi B hβ v n))

theorem free_bulk_same_limit (v : Fin N → ℝ) (β : ℝ) :
    Tendsto (fun n => chainOverlap V η v β n - bulkOverlap V η v β n) atTop (𝓝 0) := by
  obtain ⟨B⟩ := buffer_exists (one_le_correctionBound η β)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (free_bulk_overlap he hi B le_rfl v)
    (boxCost_tendsto_zero 2 (sum_nonneg fun _ _ => B.currentCost_nonneg η V v _)
      B.rho_pos.le B.rho_lt)

variable (hy : y ≠ 0) (ht : Test V h σ (V.act y))
include hy ht

/-- The ordinary infinite-state current overlap at an arbitrary real
inverse temperature, including zero. -/
theorem bulk_overlap (v : Fin N → ℝ) (β : ℝ) :
    Tendsto (bulkOverlap V η v β) atTop
      (𝓝 ((σ:ℂ) * meanSusceptibility (susceptibility η (V.act v)) β)) := by
  have h := (free_overlap he hi hy ht v β).sub (free_bulk_same_limit he hi v β)
  simpa only [sub_sub_cancel, sub_zero] using h

theorem bulk_overlap_nonzero (hσ : σ ≠ 0) (hv : V.act v ≠ 0) (β : ℝ) :
    ∃ a : ℝ, 0 < σ * a ∧ a ≠ 0 ∧ Tendsto (bulkOverlap V η v β) atTop (𝓝 (a:ℂ)) := by
  obtain ⟨a,h₁,h₂,h₃⟩ := free_overlap_nonzero he hi hy ht hσ hv β
  refine ⟨a,h₁,h₂,?_⟩
  simpa only [sub_sub_cancel, sub_zero] using h₃.sub (free_bulk_same_limit he hi v β)

end Kpz.ThermalState
