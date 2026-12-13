import Kpz.Headline.TraceScaling
import Kpz.Headline.StationaryHeight

/-!
# Transferring a height comparison to finite open chains
-/

noncomputable section

open Set Filter Real Matrix
open scoped Topology

namespace Kpz.Headline

variable {d : ℕ} {c : ℝ → ℤ → ℝ} {H : ℝ → ℝ}

private theorem uniform_height (hscale : CommonScaling) (hd : 2 ≤ d)
    (hH : ∀ x, Tendsto (fun N => height c N x) atTop (𝓝 (H x)))
    {q : Matrix (Fin d) (Fin d) ℂ} (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0)
    (h : Thermodynamic q c) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℝ in atTop, ∀ x, |height c N x - H x| < ε := by
  obtain ⟨c',G,hc',hm,_,_,hb,⟨a,C,ha,hC,hr⟩,_⟩ := hscale d hd
  have he : c = c' := h.unique (hc' q hh hn ht)
  subst c'
  have hlim : Tendsto (fun N : ℝ => 4*√(C*N^(-a))) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop ha).const_mul C).sqrt.const_mul 4)
  filter_upwards [h.height_rate hd hh hn ht hm.measurable hb hC hr,
    hlim.eventually (gt_mem_nhds hε)] with N hN hN'
  intro x
  rw [tendsto_nhds_unique (hH x) (h.height_tendsto hd hh hn ht hm.measurable hb ha hC hr x)]
  exact (hN x).trans_lt hN'

/-- A single limiting height for all charges. The quantitative gap holds
also at any sufficiently large time, before taking the limit in time or
in the radius of the open chain. -/
def StationaryExclusion (d : ℕ) : Prop :=
  ∃ (c : ℝ → ℤ → ℝ) (H : ℝ → ℝ),
    (∀ x : ℝ, Tendsto (fun N : ℝ => ∑' j : ℤ, |x-(j:ℝ)/N^2| * c (N^3) j) atTop (𝓝 (H x))) ∧
    HeightGap H 0.0001467 ∧
    (∀ᶠ N : ℝ in atTop, HeightGap (height c N) 0.0001465) ∧
    ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 →
      Thermodynamic q c ∧
      (∀ n : ℝ → ℕ, (∀ᶠ N : ℝ in atTop, 128*N^3 ≤ n N) → ∀ x,
        Tendsto (fun N => finiteMoment q (n N) N x) atTop (𝓝 (H x))) ∧
      ∀ᶠ N : ℝ in atTop, ∀ n : ℕ, 128*N^3 ≤ n → HeightGap (finiteMoment q n N) 0.0001465

theorem CommonScaling.stationary_of_height (hscale : CommonScaling) (hd : 2 ≤ d)
    {q₀ : Matrix (Fin d) (Fin d) ℂ} (hh : q₀ᴴ = q₀) (hn : q₀ ≠ 0) (ht : trace q₀ = 0)
    (hH₀ : ∀ c, Thermodynamic q₀ c → ∀ x, Tendsto (fun N => height c N x) atTop (𝓝 (H x)))
    (hg : CloseToColour H) : StationaryExclusion d := by
  obtain ⟨c,_,hc,_⟩ := hscale d hd
  have hq : Thermodynamic q₀ c := hc _ hh hn ht
  have hH := hH₀ c hq
  have hu := uniform_height hscale hd hH hh hn ht hq (show (0:ℝ)<1/10^8 by norm_num)
  refine ⟨c,H,?_,hg.gap,?_,?_⟩
  · intro x
    exact (hH x).congr' (Eventually.of_forall fun N =>
      hq.height_eq hd hh ht N x)
  · filter_upwards [hu] with N hN
    exact hg.stable (fun x _ => by linarith only [hN x])
  · intro q hh hn ht
    have ha : Thermodynamic q c := hc q hh hn ht
    refine ⟨ha,fun n hn' x => (ha.moment_limit hd hh hn ht x hn').mpr (hH x),?_⟩
    filter_upwards [hu,ha.finite_moment hd hh hn ht (by norm_num : (0:ℝ) ≤ 1.8)
      (show (0:ℝ)<1/10^8 by norm_num)] with N hN hf
    intro n hn'
    apply hg.stable
    intro x hx
    refine (abs_sub_le _ (height c N x) _).trans ?_
    have hf' := hf n hn' x (by rw [abs_of_nonneg hx.1]; exact hx.2)
    linarith only [hN x,hf']

end Kpz.Headline
