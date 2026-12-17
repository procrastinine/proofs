import Kpz.ThermalRegister.CutUnitCurrent

/-!
# A localized initial current for the thermal sweep estimates

Choose a radius in advance. A single local test then approximates the
infinite thermal current and its finite imaginary-time average. Its
leakage to either half has the same arbitrarily fast geometric bound.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace GibbsLimit

open Filter
open scoped Topology

variable [NeZero d] {η : Bond d} {β : ℝ} (G : GibbsLimit η β)
    {q : ℝ} {v : One d}

theorem start_current (hc : η.Conserves v) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 1 ≤ r →
    ∃ A : CutSeries Unit d, LocalCut A ∧ (∀ᶠ n in atTop, Middle n r (A n)) ∧
      (Train.unit η).NormBound β A C ∧
      (∀ b, (Train.unit η).HalfBound β b A (C*(1/q)^r)) ∧
      (∀ n, r ≤ n+1 → ‖A n - (Train.unit η).imagAverage β n
        (siteHom Unit (Cfg d (edges n+1)) (padL d 0 (edges n+1) (n+1) 2 (η.jcur2 v)))‖ ≤
        C*(1/q)^r) ∧
      (∀ w : Loc d, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        deviation ((Train.unit η).centre n) β (A n - physicalLeft (Gate.unitGate d) w n) ≤
          ‖G.averagedCurrent v - G.form.embed w‖ + C*(1/q)^r + ε) := by
  let J := η.jcur2 v
  let C := max 1 (max (sourceSize η β J (fun _ => 1)) (sourcePrice η β J q))
  have hp : 0 < q := by linarith
  have hu : sourceSize η β J (fun _ => 1) ≤ C :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have he : sourcePrice η β J q ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨C,one_pos.trans_le (le_max_left _ _),?_⟩
  intro r hr
  let u := sourceBox η β J (fun _ => 1) r
  have ht := source_test η β J UnitWeight.one hr
  have hd : sourcePrice η β J q * (1/q)^r ≤ C * (1/q)^r :=
    mul_le_mul_of_nonneg_right he (by positivity)
  refine ⟨physicalLeft (Gate.unitGate d) u,physicalLeft_site _ _,?_,?_,?_,?_,?_⟩
  · refine Eventually.of_forall fun n => ?_
    rw [physical_unit]
    intro b j hj
    apply comm_siteHom_of
    cases b
    · exact (fixed_central ht.support n).2 j hj
    · exact (fixed_central ht.support n).1 j hj
  · intro ε hε
    filter_upwards [eventually_ge_atTop r] with n hn
    refine ((Train.unit η).rms_le β n _).trans ?_
    rw [physical_unit,siteBox,inBox_zero]
    exact (norm_siteHom _ _).trans ((ht.grow (by omega)).bound.trans
      (hu.trans (le_add_of_nonneg_right hε.le)))
  · intro b ε hε
    filter_upwards [eventually_ge_atTop r] with n hn
    exact (unit_half β hc hq hr (by omega : r ≤ n+1) b).mono
      (hd.trans (le_add_of_nonneg_right hε.le))
  · exact fun n hn => (unit_error η β J hq hr hn).trans hd
  · intro w ε hε
    have hx : ‖G.form.embed (u-w)‖ ≤ ‖G.averagedCurrent v - G.form.embed w‖ + C*(1/q)^r := by
      rw [map_sub,add_comm]
      rw [← sub_add_sub_cancel (G.form.embed u) (G.averagedCurrent v) (G.form.embed w)]
      exact (norm_add_le _ _).trans (add_le_add
        ((G.source_error J UnitWeight.one hq hr).trans hd) le_rfl)
    filter_upwards [(G.deviation_limit (u-w)).eventually
      (gt_mem_nhds (hx.trans_lt (lt_add_of_pos_right _ hε)))] with n hn
    rw [unit_deviation]
    exact hn.le

end GibbsLimit
end Kpz.ThermalTransport
