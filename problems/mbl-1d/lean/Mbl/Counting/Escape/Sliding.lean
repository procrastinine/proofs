module

public import Mbl.Counting.Escape.Uniform

/-!
# Escape uniformly over the starting time

Translation of a time window acts by a unitary on the vector-valued
average. Its distance to the conserved projection is therefore exactly
independent of the starting time. The resulting finite-range estimate
is uniform even if the starting time is chosen after fixing the window
length.
-/

@[expose] public section

noncomputable section

namespace Mbl.Counting.Escape

open Finset MeasureTheory Filter Mbl.Limits
open Mbl.LateTime (mean mean_finsetSum)
open scoped Topology InnerProductSpace

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [AddGroup G] {D : Dynamics E} {e : G → E} {p : ℝ → G → ℝ}

/-- Ordinary sampling on the interval [u,u+T]. -/
def moving (f : ℝ → ℝ) (u T : ℝ) := T⁻¹ * ∫ t in u..u+T, f t

theorem translate_mean (D : Dynamics E) (x : E) (u T : ℝ) :
    D.mean u (u+T) x = D.U u (D.mean 0 T x) := by
  let L := (D.U u).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  change _ = L (D.mean 0 T x)
  rw [Dynamics.mean,Dynamics.mean,add_sub_cancel_left,sub_zero,L.map_smul,
    ← L.intervalIntegral_comp_comm ((D.continuous x).intervalIntegrable _ _)]
  have he (t : ℝ) : L (D.U t x) = D.U (u+t) x := (D.add _ _ _).symm
  simp_rw [he]
  rw [intervalIntegral.integral_comp_add_left (fun t => D.U t x) u,add_zero]

/-- The norm error of a single unshifted vector average controls
every translated coefficient. -/
theorem moving_bound (D : Dynamics E) (x y : E) (u T : ℝ) :
    |moving (fun t => (⟪x,D.U t y⟫_ℂ).re) u T - (⟪x,D.conserved y⟫_ℂ).re| ≤
      ‖x‖ * ‖D.mean 0 T y - D.conserved y‖ := by
  have he : moving (fun t => (⟪x,D.U t y⟫_ℂ).re) u T =
      (⟪x,D.mean u (u+T) y⟫_ℂ).re := by
    rw [moving,D.mean_inner,add_sub_cancel_left,Complex.smul_re,← Complex.reCLM_apply,
      ← Complex.reCLM.intervalIntegral_comp_comm
        ((continuous_const.inner (𝕜 := ℂ) (D.continuous y)).intervalIntegrable _ _)]
    rfl
  rw [he,← Complex.sub_re,← inner_sub_right]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq ?_)
  rw [translate_mean,← D.conserved_fixed y u,← map_sub,LinearIsometryEquiv.norm_map,D.conserved_fixed]

namespace Law

variable (h : Law D e p)

include h

theorem moving_point (k : G) (u T : ℝ) :
    |moving (fun t => p t k) u T - g D e k| ≤ ‖D.mean 0 T (e 0) - D.conserved (e 0)‖ := by
  have hb := h.packet_norm {k}
  rw [sum_singleton,card_singleton,Nat.cast_one] at hb
  have hk : ‖e k‖ ≤ 1 := by nlinarith
  have he := moving_bound D (e k) (e 0) u T
  simp only [h.coefficient,sub_zero] at he
  exact he.trans (mul_le_of_le_one_left (norm_nonneg _) hk)

theorem moving_event (S : Finset G) (u T : ℝ) :
    |moving (event p S) u T - ∑ k ∈ S, g D e k| ≤
      S.card * ‖D.mean 0 T (e 0) - D.conserved (e 0)‖ := by
  have he : moving (event p S) u T = ∑ k ∈ S, moving (fun t => p t k) u T := by
    unfold moving event
    rw [intervalIntegral.integral_finsetSum (f := fun k t => p t k)
      (fun k _ => (h.continuous k).intervalIntegrable _ _),Finset.mul_sum]
  rw [he,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := S) (fun k _ => h.moving_point k u T)

/-- A quantitative uniform limit over the origin of the window. -/
theorem uniform_moving (S : Finset G) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T in atTop, ∀ u : ℝ, |moving (event p S) u T - ∑ k ∈ S, g D e k| < δ := by
  have ht : Tendsto (fun T : ℝ => D.mean 0 T (e 0)) atTop (𝓝 (D.conserved (e 0))) :=
    D.mean_ergodic (a := fun _ => 0) (b := id) (by simp only [sub_zero]; exact tendsto_id) _
  have hb := (tendsto_iff_norm_sub_tendsto_zero.mp ht).const_mul (S.card : ℝ)
  rw [mul_zero] at hb
  filter_upwards [hb.eventually_lt_const hδ] with T hT
  exact fun u => (h.moving_event S u T).trans_lt hT

/-- Taking the supremum before the large-time limit does not change
the limiting weight of a finite range. -/
theorem sup_moving_limit (S : Finset G) :
    Tendsto (fun T => ⨆ u : ℝ, moving (event p S) u T) atTop
      (𝓝 (∑ k ∈ S, g D e k)) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [h.uniform_moving S (half_pos hδ)] with T hT
  let b := ∑ k ∈ S, g D e k
  have hu (u : ℝ) : moving (event p S) u T ≤ b + δ/2 := by
    have hh := (abs_lt.mp (hT u)).2
    unfold b
    linarith
  have hb : BddAbove (Set.range (fun u => moving (event p S) u T)) :=
    ⟨_,by rintro _ ⟨u,rfl⟩; exact hu u⟩
  rw [Real.dist_eq,abs_lt]
  have h₁ := le_ciSup hb 0
  have h₂ := ciSup_le hu
  unfold b at h₂
  constructor <;> linarith [(abs_lt.mp (hT 0)).1]

theorem sup_moving_escape (hz : g D e 0 = 0) (S : Finset G) :
    Tendsto (fun T => ⨆ u : ℝ, moving (event p S) u T) atTop (𝓝 0) := by
  have hu := h.sum_le_return S
  rw [hz,mul_zero] at hu
  simpa only [le_antisymm hu (sum_nonneg (fun k _ => h.g_nonneg k))] using h.sup_moving_limit S

end Law

end Mbl.Counting.Escape
