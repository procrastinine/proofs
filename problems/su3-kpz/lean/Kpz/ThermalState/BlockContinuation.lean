import Kpz.ThermalState.BlockMark

/-!
# Independent Gibbs blocks after a renewal

With the left end fixed, the first positive-length block consumes at
least one site of a nonempty word. Induction on the support therefore
gives the half-line Gibbs limit and identifies it with successive
independent contractions of the positive interval states.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

open Kpz.Rows Kpz.Experiment
variable (η : Bond d) (β : ℝ) (S : Scale (Z η β)) {x : Word d}

theorem starts_marked (x : Word d) (m : ℕ) :
    total η β S x 0 (m+1) = marked η β S x 0 m := by
  simpa only [zero_add, range_zero, sum_empty, add_zero] using split_first η β S x 0 m

theorem total_converges (hx : Stops x n) : ∃ z, Tendsto (total η β S x 0) atTop (𝓝 z) := by
  induction n generalizing x with
  | zero =>
    refine ⟨(law η β S).c, ?_⟩
    exact (law η β S).complex_converges.congr'
      (Eventually.of_forall fun m => (total_of_identity η β S hx 0 m).symm)
  | succ n ih =>
    have hs (j : ℕ) := ih ((hx.skip (j+1)).mono (by omega : n+1-(j+1) ≤ n))
    choose F hF using hs
    refine ⟨∑' j, part η β S x 0 (0+j) * F j, (tendsto_add_atTop_iff_nat 1).mp ?_⟩
    exact (marked_limit η β S hx 0 hF).2.congr'
      (Eventually.of_forall fun m => (starts_marked η β S x m).symm)

/-- Expectation on a half-line whose first site starts a block. -/
def continuation (x : Word d) :=
  limUnder atTop (fun m => gibbs (η.HZ 0 m) β (word x 0 m))

theorem continuation_tendsto (hx : Stops x n) :
    Tendsto (fun m => gibbs (η.HZ 0 m) β (word x 0 m)) atTop (𝓝 (continuation η β x)) := by
  obtain ⟨S⟩ := scale_exists η β
  obtain ⟨z,hz⟩ := total_converges η β S hx
  have hc : ((law η β S).c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (law η β S).cpos.ne'
  have ht : Tendsto (fun m => gibbs (η.HZ 0 m) β (word x 0 m)) atTop
      (𝓝 (z / ((law η β S).c:ℂ))) := by
    refine (hz.div (law η β S).complex_converges hc).congr' (Eventually.of_forall fun m => ?_)
    simp only [Pi.div_apply, total]
    rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr ((law η β S).upos m).ne')]
  rw [continuation, ht.limUnder_eq]
  exact ht

theorem norm_continuation (hx : Stops x n) :
    ‖continuation η β x‖ ≤ ‖word x 0 n‖ := by
  apply le_of_tendsto (continuation_tendsto η β hx).norm
  filter_upwards [eventually_ge_atTop n] with m hm
  refine (norm_gibbs_le _ _ _ (η.HZ_conjTranspose _ _)).trans ?_
  rw [← word_pad hx (by omega : 0+n ≤ m)]
  exact norm_padL_le (by omega) 0 _

theorem continuation_empty (hx : Stops x 0) : continuation η β x = 1 := by
  apply tendsto_nhds_unique (continuation_tendsto η β hx)
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun m => ?_)
  simp only [hx.identity, gibbs_one _ _ (η.HZ_conjTranspose _ _)]

theorem total_tendsto (hx : Stops x n) :
    Tendsto (total η β S x 0) atTop (𝓝 (((law η β S).c:ℂ) * continuation η β x)) :=
  (law η β S).complex_converges.mul (continuation_tendsto η β hx)

/-- Conditional product with the first block starting a prescribed
number of sites before the observation, including its probability. -/
def markValue (x : Word d) (l : ℕ) :=
  ∑' j, part η β S x l (l+j) * continuation η β (skip x (j+1))

theorem marked_tendsto (hx : Stops x n) (l : ℕ) :
    Tendsto (marked η β S x l) atTop (𝓝 (((law η β S).c:ℂ) * markValue η β S x l)) := by
  have h := (marked_limit η β S hx l (fun j => total_tendsto η β S (hx.skip (j+1)))).2
  rw [markValue, ← tsum_mul_left]
  convert h using 2
  exact tsum_congr fun j => mul_left_comm _ _ _

theorem continuation_step (hx : Stops x n) :
    continuation η β x = ∑' j, part η β S x 0 j * continuation η β (skip x (j+1)) := by
  have h := (tendsto_add_atTop_iff_nat 1).mpr (total_tendsto η β S hx)
  simp_rw [starts_marked] at h
  have e := tendsto_nhds_unique h (marked_tendsto η β S hx 0)
  simp only [markValue, zero_add] at e
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (law η β S).cpos.ne') e

end Kpz.ThermalState.Block
