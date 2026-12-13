module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp

/-!
# Propagation of exponential rates by rotations of one disc

For contractions whose modulus at the centre has zero limiting
logarithmic rate, no fixed boundary arc can be exponentially small.
A finite product of rotations suffices, without any restriction on zeros.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Metric Set Real

def turn (c u z : ℂ) := c + u*(z-c)

private theorem turn_dist (c z : ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    dist (turn c u z) c = dist z c := by
  simp [turn, dist_eq_norm, hu]

/-- An arc bound with an exponent independent of the function. -/
theorem arc_bound {c x : ℂ} (hx : x ≠ c) {U : Set ℂ}
    (hu : IsOpen U) (hxu : x ∈ U) :
    ∃ k : ℕ, ∀ (F : ℂ → ℂ) (M : ℝ),
      DifferentiableOn ℂ F (closedBall c (dist x c)) →
      (∀ z ∈ closedBall c (dist x c), ‖F z‖ ≤ 1) →
      (∀ z ∈ U, ‖F z‖ ≤ M) →
      ‖F c‖^k ≤ M := by
  let r := dist x c
  have hr := dist_pos.mpr hx
  let A := {u : ℂ // ‖u‖ = 1}
  let V (u : A) := (turn c u.val) ⁻¹' U
  have hv (u : A) : IsOpen (V u) :=
    hu.preimage (by unfold turn; fun_prop)
  have hcov : sphere c r ⊆ ⋃ u, V u := by
    intro z hz
    have he : dist z c = dist x c := hz
    have hn : z-c ≠ 0 := sub_ne_zero.mpr (dist_pos.mp (he ▸ hr))
    rw [dist_eq_norm, dist_eq_norm] at he
    let u : A := ⟨(x-c)/(z-c), by rw [norm_div, ← he, div_self (norm_ne_zero_iff.mpr hn)]⟩
    refine mem_iUnion.mpr ⟨u, ?_⟩
    change c+(x-c)/(z-c)*(z-c) ∈ U
    rwa [div_mul_cancel₀ _ hn, add_sub_cancel]
  obtain ⟨s,hs⟩ := (isCompact_sphere c r).elim_finite_subcover V hv hcov
  refine ⟨s.card, fun F M hd hb hM => ?_⟩
  let P : ℂ → ℂ := fun z => ∏ u ∈ s, F (turn c u.val z)
  have hp : DifferentiableOn ℂ P (closedBall c r) := by
    refine DifferentiableOn.fun_finsetProd fun u _ => hd.comp (f := turn c u.val) ?_ ?_
    · unfold turn
      fun_prop
    · intro z hz
      rw [mem_closedBall, turn_dist _ _ u.property]
      exact hz
  have hfront (z : ℂ) (hz : z ∈ frontier (ball c r)) : ‖P z‖ ≤ M := by
    rw [frontier_ball _ hr.ne'] at hz
    obtain ⟨u,hu,hz'⟩ := mem_iUnion₂.mp (hs hz)
    unfold P
    rw [norm_prod, ← mul_prod_erase _ _ hu]
    refine le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_) (hM _ hz')
    refine prod_le_one₀ (fun _ _ => norm_nonneg _) (fun v _ => hb _ ?_)
    rw [mem_closedBall, turn_dist _ _ v.property]
    exact (mem_sphere.mp hz).le
  have hc := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hp.diffContOnCl_ball Subset.rfl) hfront (subset_closure (mem_ball_self hr))
  simpa [P, turn, norm_pow] using hc

variable {ι : Type*} {l : Filter ι} [l.NeBot]

/-- The upper rate is nonnegative at every point of saturation of a
continuous local majorant. -/
theorem saturated_arc {c x : ℂ} (hx : x ≠ c) (F : ι → ℂ → ℂ) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hc : ∀ i, F i c ≠ 0)
    (hd : ∀ i, DifferentiableOn ℂ (F i) (closedBall c (dist x c)))
    (hb : ∀ i, ∀ z ∈ closedBall c (dist x c), ‖F i z‖ ≤ 1)
    (h : Tendsto (fun i => log ‖F i c‖ / w i) l (𝓝 0))
    {B : ℂ → ℝ} (hB : ContinuousAt B x)
    (hu : ∀ᶠ z in 𝓝 x, ∀ i, ‖F i z‖ ≤ exp (B z * w i)) :
    0 ≤ B x := by
  by_contra! h0
  have ht : B x < B x / 2 := by linarith
  have hu' : ∀ᶠ z in 𝓝 x, ∀ i, ‖F i z‖ ≤ exp ((B x/2)*w i) := by
    filter_upwards [hu, hB.eventually (gt_mem_nhds ht)] with z hz he i
    exact (hz i).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right he.le (hw i).le))
  obtain ⟨U,hsub,hopen,hmem⟩ := _root_.mem_nhds_iff.mp hu'
  obtain ⟨k,hk⟩ := arc_bound hx hopen hmem
  have hlim := h.const_mul (k:ℝ)
  have hbad : (k:ℝ)*0 ≤ B x/2 := by
    refine le_of_tendsto hlim (Eventually.of_forall fun i => ?_)
    rw [← mul_div_assoc, div_le_iff₀ (hw i), ← Real.log_pow]
    exact (Real.log_le_iff_le_exp (pow_pos (norm_pos_iff.mpr (hc i)) _)).mpr
      (hk (F i) _ (hd i) (hb i) (fun z hz => hsub hz i))
  linarith

end Quench.Potts
end
