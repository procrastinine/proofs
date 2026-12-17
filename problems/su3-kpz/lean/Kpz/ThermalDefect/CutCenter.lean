import Kpz.ThermalDefect.CutInterchange
import Kpz.ThermalTransport.RegisterMean

/-!
# Removing the disconnected part of the register pairing

An observable approximable by fixed physical tests has the same
limiting mean with or without the incoming end correction.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound
open Kpz.Rows Kpz.Rows.Finite Kpz.Setting Kpz.ThermalCurrent Kpz.ThermalState
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker InnerProductSpace ComplexConjugate

namespace Kpz.ThermalTransport

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {G : GibbsLimit η β}
    {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    [Nonempty α] [Nonempty γ] {R : Gate α d} {S : Gate γ d}

open Laurent
open Kpz.Yangian.Mixed

namespace Auxiliary

variable {n : ℕ}

lemma mean_square {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H A : Matrix ι ι ℂ) (β : ℝ) (hH : Hᴴ = H) :
    ‖gibbs H β A‖^2 ≤ (gibbs H β (Aᴴ * A)).re := by
  simpa only [conjTranspose_one,Matrix.one_mul,gibbs_one _ _ hH,Complex.one_re,one_mul]
    using gibbs_cauchy H 1 A β hH

end Auxiliary

namespace Train

lemma mean_local (T : Train η R) (β : ℝ) (v : Loc d) :
    Tendsto (fun n => gibbs (T.energy false n) β (siteBox α n v) -
      gibbs (free η α (edges n)) β (siteBox α n v)) atTop (𝓝 0) := by
  obtain ⟨r,hr⟩ := v.2
  have hd : ∀ᶠ n in atTop, ‖inBox n 0 v‖ ≤ (d:ℝ)^(2*r+1) * ‖v‖ := by
    filter_upwards [eventually_ge_atTop r] with n hn
    exact Supported.op_norm hr n 0 (by omega)
  have he := end_limit η β false (X:=fun n => T.C (edges n) false)
    (fun n => T.local_term _ false) (fixed_central hr) hd
  have hg (n : ℕ) : gibbs (free η α (edges n)) β (siteBox α n v) =
      gibbs (chainH η n) β (inBox n 0 v) := by
    rw [siteBox,free,gibbs_joint,Gate.ptrA_siteHomG]
    rfl
  simp_rw [hg]
  exact he

end Train

theorem LocalApproximation.mean {A : CutSeries α d} {v : ℕ → Loc d}
    (h : LocalApproximation η β A v) (T : Train η R) :
    Tendsto (fun n => gibbs (T.energy false n) β (A n) -
      gibbs (free η α (edges n)) β (A n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let c := comparison η β T.B
  have hc : 0 ≤ c := comparison_nonneg _ _ _
  let δ := (ε/4)^2 / (c+1)
  have hd : 0 < δ := by unfold δ; positivity
  have he : (c+1)*δ = (ε/4)^2 := by unfold δ; field_simp
  obtain ⟨m,hm⟩ := (h δ hd).exists
  filter_upwards [hm,Metric.tendsto_nhds.mp (T.mean_local β (v m)) (ε/4)
    (by positivity)] with n hn hv
  let X := A n - siteBox α n (v m)
  have h₁ : ‖gibbs (T.energy false n) β X‖ ≤ ε/4 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    refine (mean_square _ _ _ (T.energy_herm _ _)).trans ?_
    refine ((T.local_term (edges n) false).compare η β _).trans ?_
    exact (mul_le_mul_of_nonneg_left hn hc).trans (by linarith)
  have h₂ : ‖gibbs (free η α (edges n)) β X‖ ≤ ε/4 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    refine (mean_square _ _ _ (free_herm _)).trans (hn.trans ?_)
    linarith [mul_nonneg hc hd.le]
  rw [dist_zero_right] at hv ⊢
  let Y := gibbs (T.energy false n) β (siteBox α n (v m)) -
    gibbs (free η α (edges n)) β (siteBox α n (v m))
  rw [show gibbs (T.energy false n) β (A n) - gibbs (free η α (edges n)) β (A n) =
      (gibbs (T.energy false n) β X - gibbs (free η α (edges n)) β X) + Y from by
        simp only [X,Y,gibbs_sub]; abel]
  refine (norm_add_le _ _).trans_lt ?_
  have hy : ‖Y‖ < ε/4 := hv
  exact lt_of_le_of_lt (add_le_add (norm_sub_le _ _) (le_refl _)) (by linarith)

end Kpz.ThermalTransport
