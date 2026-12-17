import Kpz.ThermalState.MarkLimit

/-!
# Moving observables under the finite marked law

A pointwise limit for each fixed marked configuration and a uniform
polynomial bound on valid configurations suffice. There is no
hypothesis on the value assigned if a block does not fit in the
finite interval.
-/

noncomputable section
open Finset Filter Topology
namespace Kpz.ThermalState.Block

namespace Law
variable (L : Law) {l r : ℕ → ℕ} {f : ℕ → Mark → ℂ} {g : Mark → ℂ}
  {C : ℝ} {k : ℕ} {u : ℕ → ℂ}

/-- Weight of the outer free intervals and the blocks at the bond. -/
def bridge (l r : ℕ) (m : Mark) :=
  (L.outside l (Mark.left m) * L.outside r (Mark.right m)) * (L.markRaw m:ℂ)

theorem bridge_invalid (l r : ℕ) (m : Mark)
    (h : ¬ (Mark.left m ≤ l ∧ Mark.right m ≤ r)) : L.bridge l r m = 0 := by
  unfold bridge outside
  split_ifs <;> first | exact False.elim (h ⟨by assumption, by assumption⟩) | simp

theorem bridge_norm (l r : ℕ) (m : Mark) :
    ‖L.bridge l r m‖ ≤ (L.c+L.K)^2 * L.markRaw m := by
  rw [bridge, norm_mul, norm_mul, Complex.norm_of_nonneg (L.raw_pos _).le, sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (L.outside_bound _ _) (L.outside_bound _ _) (norm_nonneg _)
      (add_nonneg L.cpos.le L.bound)) (L.raw_pos _).le

theorem bridge_tendsto (hl : Tendsto l atTop atTop) (hr : Tendsto r atTop atTop) (m : Mark) :
    Tendsto (fun n => L.bridge (l n) (r n) m) atTop (𝓝 ((L.c:ℂ) * (L.mark m:ℂ))) := by
  rw [mark, Complex.ofReal_mul, ← mul_assoc]
  exact (((L.outside_tendsto _).comp hl).mul ((L.outside_tendsto _).comp hr)).mul_const _

theorem moving_summable (hl : Tendsto l atTop atTop) (hr : Tendsto r atTop atTop)
    (hb : ∀ n m, Mark.left m ≤ l n → Mark.right m ≤ r n → ‖f n m‖ ≤ C * (Mark.width m:ℝ)^k)
    (ht : ∀ m, Tendsto (fun n => f n m) atTop (𝓝 (g m))) :
    Summable (fun m => (L.mark m:ℂ) * g m) := by
  have h : ∀ m, ‖g m‖ ≤ C * (Mark.width m:ℝ)^k := by
    intro m
    refine le_of_tendsto (ht m).norm ?_
    filter_upwards [hl.eventually (eventually_ge_atTop (Mark.left m)),
      hr.eventually (eventually_ge_atTop (Mark.right m))] with n h1 h2
    exact hb n m h1 h2
  simpa only [mark, Complex.ofReal_mul, mul_assoc] using (L.integrable h).mul_left (L.c:ℂ)

theorem bridge_limit (hl : Tendsto l atTop atTop) (hr : Tendsto r atTop atTop) (hc : 0 ≤ C)
    (hb : ∀ n m, Mark.left m ≤ l n → Mark.right m ≤ r n → ‖f n m‖ ≤ C * (Mark.width m:ℝ)^k)
    (ht : ∀ m, Tendsto (fun n => f n m) atTop (𝓝 (g m))) :
    Tendsto (fun n => ∑' m, L.bridge (l n) (r n) m * f n m) atTop
      (𝓝 ((L.c:ℂ) * ∑' m, (L.mark m:ℂ) * g m)) := by
  rw [← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence
    ((L.raw_moment k).mul_left ((L.c+L.K)^2*C)) ?_ ?_
  · intro m
    rw [← mul_assoc]
    exact (L.bridge_tendsto hl hr m).mul (ht m)
  · refine Eventually.of_forall fun n m => ?_
    by_cases h : Mark.left m ≤ l n ∧ Mark.right m ≤ r n
    · rw [norm_mul, mul_mul_mul_comm ((L.c+L.K)^2)]
      exact mul_le_mul (L.bridge_norm _ _ _) (hb n m h.1 h.2) (norm_nonneg _)
        (mul_nonneg (sq_nonneg _) (L.raw_pos _).le)
    · rw [L.bridge_invalid _ _ _ h, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) hc)
        (mul_nonneg (L.raw_pos _).le (by positivity))

/-- A Gibbs observable whose weighted matrix formula uses the marked
law converges to the stationary average of its pointwise limits. -/
theorem moving_limit (hl : Tendsto l atTop atTop) (hr : Tendsto r atTop atTop) (hc : 0 ≤ C)
    (hb : ∀ n m, Mark.left m ≤ l n → Mark.right m ≤ r n → ‖f n m‖ ≤ C * (Mark.width m:ℝ)^k)
    (ht : ∀ m, Tendsto (fun n => f n m) atTop (𝓝 (g m)))
    (he : ∀ n, (L.u (l n+r n+2):ℂ) * u n =
      ∑' m, L.bridge (l n) (r n) m * f n m) :
    Tendsto u atTop (𝓝 (∑' m, (L.mark m:ℂ) * g m)) := by
  have hu : Tendsto (fun n => l n+r n+2) atTop atTop :=
    tendsto_atTop_mono (f := l) (fun n => by omega) hl
  have h := (L.bridge_limit hl hr hc hb ht).div (L.complex_converges.comp hu)
    (Complex.ofReal_ne_zero.mpr L.cpos.ne')
  rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr L.cpos.ne')] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Pi.div_apply, Function.comp_apply, ← he]
  rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (L.upos _).ne')]

end Law
end Kpz.ThermalState.Block
