import Kpz.ThermalCurrent.SparseFlowGap
import Kpz.ThermalCurrent.VertexGradeFamily
import Kpz.ThermalVertex.UniformGate
import Kpz.ThermalVertex.GraphResponse

/-!
# Two estimates for rational scattering

The upper estimate uses a rotation at zero rapidity. For the lower
estimate the number of spectral bands and the spacings between them
are immaterial. It suffices to have trace absorption, an intertwining
operator and quadratic growth of the spin variance.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open Kpz.ThermalVertex Filter
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {N d : ℕ} [NeZero d] {η : Bond d}
    {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] [∀ j, Nonempty (ι j)]
    {A : ∀ s, Rep S.𝔤 (ι s)} {X : ∀ s, 1 ≤ s → AbsorbingGraph S (A s)}
    {β τ : ℝ} {y v : Fin N → ℝ}


open Sparse

theorem GradedHyp.gap (hf : GradedHyp X) (hV : SingleSpin S.V) :
    ∃ K θ : ℝ, 0 ≤ K ∧ 0 ≤ θ ∧ θ < 1 ∧ ∀ᶠ s : ℕ in atTop, ∀ hs m,
      K*((1+m:ℕ):ℝ)^2 ≤ s → Gap ((X s hs).gate 0) S.V m θ := by
  obtain ⟨δ,B,L,hδ,hB,hg⟩ := hf.clusters
  obtain ⟨lo,hi,hlo,ha⟩ := hf.growth
  have hm := margin_pos S.cV_pos
  have hC := supportCost_nonneg S.V hB
  let K := supportCost S.V B / (margin S.V / 2 * δ)
  refine ⟨K,1-margin S.V/2,by unfold K; positivity,
    by linarith only [margin_half S.V], by linarith only [hm],?_⟩
  filter_upwards [hg,ha,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (S.V.cT/lo))] with s hg ha hb hs m hk
  obtain ⟨g,hc,_⟩ := hg hs
  have ht : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hv : S.V.cT ≤ (A s).cT := by
    refine le_trans ?_ ha.1
    rw [mul_comm, ← div_le_iff₀ hlo]
    exact hb.trans (le_self_pow₀ ht (by decide))
  intro n E
  refine hc.gap hB (by positivity) S.cV_pos hV hv ((X s hs).intertwines 0)
    ⟨0,S.N_pos⟩ ?_ E
  push_cast at hk
  change supportCost S.V B / (margin S.V / 2 * δ) * (1 + (m:ℝ))^2 ≤ _ at hk
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < margin S.V/2*δ)] at hk
  rwa [← mul_assoc,mul_comm _ (s:ℝ)]

theorem graph_responses (g : GibbsLimit η β) (X : ∀ s, 1 ≤ s → AbsorbingGraph S (A s))
    (he : η.h = toCfg S.h) (hy : y ≠ 0)
    (ht : Test S.V S.h τ (S.V.act y)) (hv : S.V.act v ≠ 0) (hV : SingleSpin S.V)
    (hg : ∃ lo hi : ℝ, 0 < lo ∧ ∀ᶠ s : ℕ in atTop,
      lo*(s:ℝ)^2 ≤ (A s).cT ∧ (A s).cT ≤ hi*(s:ℝ)^2) :
    g.PhysicalResponses (S.V.act v) (weight η (S.V.act v) τ β) := by
  obtain ⟨lo,hi,hlo,h⟩ := hg
  obtain ⟨K,c,hK,hc,ha⟩ := quadratic_growth A hlo h
  have hw : v ≠ 0 := fun e => hv (by rw [e,Rep.act_zero])
  refine spectral_responses g A he hy ht hv hK hc (uniformGate hV S.cV_pos hw hK hc) ?_
  filter_upwards [ha,eventually_ge_atTop 1] with s hh hs
  exact ⟨hh.1,hh.2,⟨X s hs⟩⟩

end Kpz.ThermalCurrent
