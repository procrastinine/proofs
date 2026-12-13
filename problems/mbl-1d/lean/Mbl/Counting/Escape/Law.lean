module

public import Mbl.Counting.Escape.Averages
public import Mbl.Limits.Projection

/-!
# The invariant weight of a transfer law

The transfer index can belong to any additive group. A transition
probability is a real matrix coefficient, without taking its square.
Translation invariance means that only the difference of the labels
enters. The diagonal invariant weight controls all other displacements.
-/

@[expose] public section

noncomputable section

namespace Mbl.Counting.Escape

open Finset MeasureTheory Filter Mbl.Limits
open Mbl.LateTime (mean mean_finsetSum)
open scoped Topology InnerProductSpace

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [AddGroup G] {D : Dynamics E} {e : G → E} {p : ℝ → G → ℝ}

/-- A translation-invariant family of nonnegative transition weights
of total mass at most one. Only the real parts of the Hilbert-space
coefficients are needed. -/
structure Law (D : Dynamics E) (e : G → E) (p : ℝ → G → ℝ) : Prop where
  coefficient : ∀ t i j, (⟪e i,D.U t (e j)⟫_ℂ).re = p t (i-j)
  nonneg : ∀ t k, 0 ≤ p t k
  bound : ∀ t (S : Finset G), ∑ k ∈ S, p t k ≤ 1

/-- A normalized transition law satisfies the finite mass bound. -/
theorem of_probability
    (hc : ∀ t i j, (⟪e i,D.U t (e j)⟫_ℂ).re = p t (i-j))
    (hn : ∀ t k, 0 ≤ p t k) (hs : ∀ t, HasSum (p t) 1) : Law D e p :=
  ⟨hc,hn,fun t S => ((hs t).summable.sum_le_tsum S (fun k _ => hn t k)).trans_eq
    (hs t).tsum_eq⟩

namespace Law

variable (h : Law D e p)

include h in
theorem continuous (k : G) : Continuous (fun t => p t k) := by
  have he (t : ℝ) : p t k = (⟪e k,D.U t (e 0)⟫_ℂ).re := by
    rw [h.coefficient,sub_zero]
  simp_rw [he]
  exact Complex.continuous_re.comp (continuous_const.inner (𝕜 := ℂ) (D.continuous _))

include h in
theorem continuous_sum (S : Finset G) : Continuous (fun t => ∑ k ∈ S, p t k) :=
  continuous_finsetSum S fun k _ => h.continuous k

end Law

variable [CompleteSpace E]

/-- The mass remaining at a specific displacement after averaging
over arbitrarily long time windows. -/
def g (D : Dynamics E) (e : G → E) (k : G) :=
  (⟪e k,D.conserved (e 0)⟫_ℂ).re

theorem g_zero (D : Dynamics E) (e : G → E) : g D e 0 = D.memory (e 0) := by
  rw [g,D.inner_conserved,Complex.ofReal_re]

/-- Both arguments can be projected onto the invariant subspace. -/
theorem projection_inner (D : Dynamics E) (x y : E) :
    ⟪x,D.conserved y⟫_ℂ = ⟪D.conserved x,D.conserved y⟫_ℂ := by
  have he := Submodule.starProjection_inner_eq_zero x (D.conserved y)
    (D.fixed.starProjection_apply_mem y)
  rw [inner_sub_left,sub_eq_zero] at he
  exact he

/-- The mean ergodic theorem for a real matrix coefficient. -/
theorem coefficient_limit (D : Dynamics E) (x y : E) :
    Tendsto (mean (fun t => (⟪x,D.U t y⟫_ℂ).re)) atTop (𝓝 (⟪x,D.conserved y⟫_ℂ).re) := by
  have ht : Tendsto (fun T : ℝ => D.mean 0 T y) atTop (𝓝 (D.conserved y)) :=
    D.mean_ergodic (a := fun _ => 0) (b := id) (by simp only [sub_zero]; exact tendsto_id) y
  have he (T : ℝ) : mean (fun t => (⟪x,D.U t y⟫_ℂ).re) T = (⟪x,D.mean 0 T y⟫_ℂ).re := by
    rw [mean,D.mean_inner,sub_zero,Complex.smul_re,← Complex.reCLM_apply,
      ← Complex.reCLM.intervalIntegral_comp_comm
        ((continuous_const.inner (𝕜 := ℂ) (D.continuous y)).intervalIntegrable _ _)]
    rfl
  rw [funext he]
  exact Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_const_nhds.inner (𝕜 := ℂ) ht)

namespace Law

variable (h : Law D e p)

include h

theorem shifted_limit (i j : G) :
    Tendsto (mean (fun t => p t (i-j))) atTop (𝓝 (⟪e i,D.conserved (e j)⟫_ℂ).re) := by
  simpa only [h.coefficient] using coefficient_limit D (e i) (e j)

/-- The ordinary time average of one displacement probability. -/
theorem mean_limit (k : G) :
    Tendsto (mean (fun t => p t k)) atTop (𝓝 (g D e k)) := by
  simpa only [sub_zero,g] using h.shifted_limit k 0

/-- The triangular time average has the same limit even when the
transition probability at a fixed displacement is not even in time. -/
theorem triangular_limit (k : G) :
    Tendsto (triangular (fun t => p t k)) atTop (𝓝 (g D e k)) :=
  triangular_of_mean (h.continuous k) (h.mean_limit k)

theorem g_shift (i j : G) : (⟪e i,D.conserved (e j)⟫_ℂ).re = g D e (i-j) :=
  tendsto_nhds_unique (h.shifted_limit i j) (h.mean_limit (i-j))

theorem g_nonneg (k : G) : 0 ≤ g D e k := by
  apply ge_of_tendsto (h.mean_limit k)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  rw [mean,smul_eq_mul]
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hT.le (fun _ _ => h.nonneg _ _))

theorem memory_eq (i : G) : D.memory (e i) = g D e 0 := by
  have hh := h.g_shift i i
  rwa [D.inner_conserved,Complex.ofReal_re,sub_self] at hh

/-- Cauchy–Schwarz on the invariant subspace bounds each limiting
weight by the weight of zero transfer. -/
theorem g_le_return (k : G) : g D e k ≤ g D e 0 := by
  rw [g,projection_inner]
  refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
    ((norm_inner_le_norm _ _).trans ?_))
  have h₁ := h.memory_eq k
  have h₂ := h.memory_eq 0
  unfold Dynamics.memory at h₁ h₂
  linarith [sq_nonneg (‖D.conserved (e k)‖ - ‖D.conserved (e 0)‖)]

/-- The averaged distribution is symmetric, even if the instantaneous
distribution is asymmetric. -/
theorem g_neg (k : G) : g D e (-k) = g D e k := by
  have h₁ := h.g_shift 0 k
  rw [zero_sub,projection_inner] at h₁
  rw [← h₁,g,projection_inner D (e k) (e 0),← inner_conj_symm,Complex.conj_re]

end Law

end Mbl.Counting.Escape
