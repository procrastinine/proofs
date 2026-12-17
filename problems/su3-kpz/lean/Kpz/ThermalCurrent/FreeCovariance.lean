import Kpz.ThermalCurrent.FreeApprox
import Kpz.ThermalTransport.SweepPair
import Kpz.ThermalTransport.Interior

/-!
# Two moving observables in the free Gibbs state

Each observable admits an approximation by a fixed local matrix
in the finite Gibbs norm. The two approximations can be made
simultaneously, so their centered pairing converges to the pairing
of their limits in the thermal Hilbert space.
-/

noncomputable section

open Matrix Filter Topology Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {G : GibbsLimit η β} {R : Gate α d}

variable {X Y : ∀ t : ℕ, Joint α d (edges t+1)} {v w : ℕ → Loc d}

theorem free_local_covariance (t : ℕ) (a b : Loc d) :
    covariance (free η α (edges t)) (siteBox α t a) (siteBox α t b) β =
      covariance (chainH η t) (inBox t 0 a) (inBox t 0 b) β := by
  simp only [free,siteBox,chainH,covariance,connected,conjTranspose_siteHom,← map_mul,
    gibbs_joint,Gate.ptrA_siteHomG]

theorem free_local_limit (G : GibbsLimit η β) (a b : Loc d) :
    Tendsto (fun t => covariance (free η α (edges t)) (siteBox α t a) (siteBox α t b) β)
      atTop (𝓝 ⟪G.form.embed a,G.form.embed b⟫_ℂ) := by
  simp_rw [free_local_covariance,G.inner_embed]
  exact G.converges a b 0

theorem free_local_deviation (G : GibbsLimit η β) (a : Loc d) :
    Tendsto (fun t => deviation (free η α (edges t)) β (siteBox α t a))
      atTop (𝓝 ‖G.form.embed a‖) := by
  simp_rw [deviation,free_local_covariance]
  exact G.deviation_limit a

theorem free_error (h : LocalApproximation η β X v) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ᶠ t in atTop, deviation (free η α (edges t)) β
      (X t - siteBox α t (v k)) ≤ δ := by
  filter_upwards [h (δ^2) (by positivity)] with k hk
  filter_upwards [hk] with t ht
  exact (deviation_le _ _ _ (free_herm η)).trans
    ((Real.sqrt_le_sqrt ht).trans_eq (Real.sqrt_sq hδ.le))

theorem local_fixed (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] (a : Loc d) :
    LocalApproximation η β (fun t => siteBox α t a) (fun _ => a) := by
  intro ε hε
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by
    simp [gibbs,hε.le]

section General
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H : Matrix ι ι ℂ}

omit [Nonempty ι] in
theorem covariance_sub_left (A B D : Matrix ι ι ℂ) :
    covariance H (A-B) D β = covariance H A D β - covariance H B D β := by
  simp only [covariance,connected,Matrix.conjTranspose_sub,gibbs_sub,sub_mul]
  ring

theorem covariance_dist (hH : Hᴴ = H) (A B U V : Matrix ι ι ℂ)
    {M δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hu : deviation H β U ≤ M) (hv : deviation H β V ≤ M)
    (ha : deviation H β (A-U) ≤ δ) (hb : deviation H β (B-V) ≤ δ) :
    dist (covariance H A B β) (covariance H U V β) ≤ δ * (2*M+1) := by
  have hB : deviation H β B ≤ M + 1 :=
    by linarith [(le_abs_self _).trans (deviation_diff H β B V hH)]
  have h₁ : dist (covariance H A B β) (covariance H U B β) ≤ δ * (M+1) := by
    rw [dist_eq_norm, ← covariance_sub_left]
    exact (deviation_cauchy _ _ _ _ hH).trans (mul_le_mul ha hB (Real.sqrt_nonneg _) hδ.le)
  have h₂ : dist (covariance H U B β) (covariance H U V β) ≤ M * δ := by
    rw [dist_eq_norm, ← covariance_sub_right]
    exact (deviation_cauchy _ _ _ _ hH).trans (mul_le_mul hu hb (Real.sqrt_nonneg _)
      ((Real.sqrt_nonneg _).trans hu))
  exact (dist_triangle _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
end General


theorem free_pair {x y : G.form.H}
    (hX : LocalApproximation η β X v) (hY : LocalApproximation η β Y w)
    (hx : Tendsto (fun k => G.form.embed (v k)) atTop (𝓝 x))
    (hy : Tendsto (fun k => G.form.embed (w k)) atTop (𝓝 y)) :
    Tendsto (fun t => covariance (free η α (edges t)) (X t) (Y t) β) atTop
      (𝓝 ⟪x,y⟫_ℂ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M := ‖x‖+‖y‖+1
  have hm : 0 < 2*M+1 := by unfold M; positivity
  let δ := min 1 (ε/3/(2*M+1))
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ * (2*M+1) ≤ ε/3 := (le_div_iff₀ hm).mp (min_le_right _ _)
  have hv := hx.norm.eventually (gt_mem_nhds (show ‖x‖ < M by
    unfold M; linarith [norm_nonneg y]))
  have hw := hy.norm.eventually (gt_mem_nhds (show ‖y‖ < M by
    unfold M; linarith [norm_nonneg x]))
  have hc : Tendsto (fun k => ⟪G.form.embed (v k),G.form.embed (w k)⟫_ℂ) atTop
      (𝓝 ⟪x,y⟫_ℂ) := hx.inner hy
  obtain ⟨k,h₁,h₂,h₃,h₄,h₅⟩ := ((free_error hX hd).and ((free_error hY hd).and
    (hv.and (hw.and (Metric.tendsto_nhds.1 hc (ε/3) (by positivity)))))).exists
  filter_upwards [h₁,h₂,(free_local_deviation (α := α) G (v k)).eventually (gt_mem_nhds h₃),
    (free_local_deviation (α := α) G (w k)).eventually (gt_mem_nhds h₄),
    Metric.tendsto_nhds.1 (free_local_limit (α := α) G (v k) (w k)) (ε/3) (by positivity)]
    with t ha hb hu hz ht
  have he := (covariance_dist (free_herm η) _ _ _ _ hd (min_le_left _ _)
    hu.le hz.le ha hb).trans hd'
  exact (dist_triangle _ _ _).trans_lt
    ((add_le_add he (dist_triangle _ _ _)).trans_lt
      ((add_lt_add_of_le_of_lt le_rfl (add_lt_add ht h₅)).trans_eq (by ring)))

end Kpz.ThermalCurrent
