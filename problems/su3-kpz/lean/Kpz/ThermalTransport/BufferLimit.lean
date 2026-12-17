import Kpz.ThermalTransport.ThermalSlide
import Kpz.ThermalTransport.SweepCut

/-!
# Passing a buffer estimate to the infinite thermal row

Suppose the full sweep can be approximated by tracing out the register
after a shorter interval. We take the large-volume limit first at each
fixed approximation length. The endpoint comparison gives the same
approximation in the state adapted to the train. This proves convergence
and exact preservation of the thermal norm in the limit.
-/

noncomputable section
open Matrix Filter Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Topology

namespace Kpz.ThermalTransport
open Auxiliary

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {R : Gate α d}

/-- Approximation in the free, uncentered product state, with the
larger interval taken to infinity first. -/
def LocalApproximation (η : Bond d) (β : ℝ)
    (W : ∀ n : ℕ, Joint α d (edges n+1)) (v : ℕ → Loc d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ n in atTop,
    (gibbs (free η α (edges n)) β
      ((W n - siteBox α n (v m))ᴴ * (W n - siteBox α n (v m)))).re ≤ ε

namespace LocalApproximation

variable {W : ∀ n : ℕ, Joint α d (edges n+1)} {v : ℕ → Loc d}
    (h : LocalApproximation η β W v) (T : Train η R) (G : GibbsLimit η β)

include h in
theorem deviation_bound (T : Train η R) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      deviation (T.energy false n) β (W n - siteBox α n (v m)) ≤ ε := by
  have hc := Auxiliary.comparison_nonneg η β T.B
  filter_upwards [h (ε^2 / (comparison η β T.B + 1)) (by positivity)] with m hm
  filter_upwards [hm] with n hn
  refine (deviation_le _ _ _ (T.energy_herm _ _)).trans (Real.sqrt_le_iff.mpr ⟨hε.le,?_⟩)
  refine ((T.local_term (edges n) false).compare η β _).trans ?_
  refine (mul_le_mul_of_nonneg_left hn hc).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ε]

include h T in
theorem cauchy : CauchySeq (fun m => G.form.embed (v m)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.deviation_bound T (ε/3) (by positivity))
  refine ⟨N,fun m hm l hl => ?_⟩
  rw [dist_eq_norm,← map_sub]
  refine lt_of_le_of_lt (b := ε/3 + ε/3) ?_ (by linarith)
  refine le_of_tendsto (T.tendsto_deviation G false _) ?_
  filter_upwards [hN m hm,hN l hl] with n hn hn'
  have he : siteBox α n (v m - v l) =
      (siteBox α n (v m) - W n) + (W n - siteBox α n (v l)) := by
    rw [sub_add_sub_cancel]
    unfold siteBox inBox
    rw [Submodule.coe_sub,toMat_sub,map_sub]
  rw [he]
  refine (deviation_sum _ _ _ _ (T.energy_herm _ _)).trans (add_le_add ?_ hn')
  rw [deviation_sub_comm _ _ _ _ (T.energy_herm _ _)]
  exact hn

include h T in
theorem norm_limit {c : ℝ}
    (hc : Tendsto (fun n => deviation (T.energy false n) β (W n)) atTop (𝓝 c)) :
    Tendsto (fun m => ‖G.form.embed (v m)‖) atTop (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.deviation_bound T (ε/2) (by positivity)] with m hm
  rw [Real.dist_eq,abs_sub_comm]
  refine lt_of_le_of_lt (b := ε/2) ?_ (by linarith)
  refine le_of_tendsto (hc.sub (T.tendsto_deviation G false (v m))).abs ?_
  filter_upwards [hm] with n hn
  exact (deviation_diff _ _ _ _ (T.energy_herm _ _)).trans hn

end LocalApproximation

/-- Approximation of the physical sweep on every local input. -/
def Buffered (η : Bond d) (β : ℝ) (R : Gate α d) : Prop :=
  ∀ a : Loc d, LocalApproximation η β (fullSweep R a) (finiteSweep R a)

variable (h : Buffered η β R) (T : Train η R) (G : GibbsLimit η β)

include h T in
theorem Buffered.norm_limit (a : Loc d) :
    Tendsto (fun m => ‖G.form.embed (finiteSweep R a m)‖) atTop (𝓝 ‖G.form.embed a‖) :=
  (h a).norm_limit T G (T.tendsto_full G a)

include h T in
theorem Buffered.sweepLimit : G.SweepLimit R where
  cauchy a := (h a).cauchy T G
  bound a _ hε := ((h.norm_limit T G a).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ hε))).mono (fun _ h' => le_of_lt h')

include h T in
theorem Buffered.isometry (A : G.Row R) (x : G.form.H) : ‖A.op x‖ = ‖x‖ := by
  refine DenseRange.induction_on G.form.dense x
    (isClosed_eq A.op.continuous.norm continuous_norm) fun a => ?_
  exact tendsto_nhds_unique (A.finite_limit a).norm (h.norm_limit T G a)

end Kpz.ThermalTransport
