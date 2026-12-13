import Kpz.Headline.TraceMoment
import Kpz.Headline.MomentPositive
import Kpz.Profile.WaveMomentumRate

/-!
# Uniform transfer of a wave estimate to the first moments

The thermodynamic correlation determines the shifted first moment at
every time. A power estimate for its normalized cosine transform yields
a power estimate for all offsets simultaneously. In particular, the same
limiting first moments are obtained using open chains of linear radius
in the physical time.
-/

noncomputable section

open Real Filter Matrix MeasureTheory
open scoped Topology

namespace Kpz.Headline

open Kpz.Profile.UniformColour.Certificate.Clock

variable {d : ℕ} {q : Matrix (Fin d) (Fin d) ℂ} {c : ℝ → ℤ → ℝ}
  {G : ℝ → ℝ} {N δ a C : ℝ} {n : ℝ → ℕ}

theorem Thermodynamic.height_bound (h : Thermodynamic q c) (hd : 2 ≤ d)
    (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0) (hδ : 0 < δ)
    (hm : Measurable G) (hb : ∀ p, |1-p^2*G p| ≤ 1)
    (he : ∀ p, |rescaled c N p - (1-p^2*G p)| ≤ p^2*δ^2) (x : ℝ) :
    |height c N x - (|x| + (∫ p, cos (x*p)*G p) / π)| ≤ 4*δ := by
  rw [← sub_sub, h.height_excess hd hh hn ht]
  exact excess_compare hδ (h.first_height hd hh hn ht _).1 hm
    (h.abs_rescaled_le_one hd hh hn ht _) hb he x

theorem Thermodynamic.height_rate (h : Thermodynamic q c) (hd : 2 ≤ d)
    (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0)
    (hm : Measurable G) (hb : ∀ p, |1-p^2*G p| ≤ 1) (hC : 0 < C)
    (he : ∀ᶠ N : ℝ in atTop, ∀ p, |rescaled c N p - (1-p^2*G p)| ≤ p^2*(C*N^(-a))) :
    ∀ᶠ N : ℝ in atTop, ∀ x, |height c N x - (|x| + (∫ p, cos (x*p)*G p) / π)| ≤
      4*√(C*N^(-a)) := by
  filter_upwards [he,eventually_gt_atTop 0] with N hN h₀
  exact h.height_bound hd hh hn ht (by positivity) hm hb (by rwa [Real.sq_sqrt (by positivity)])

theorem Thermodynamic.height_tendsto (h : Thermodynamic q c) (hd : 2 ≤ d)
    (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0)
    (hm : Measurable G) (hb : ∀ p, |1-p^2*G p| ≤ 1) (ha : 0 < a) (hC : 0 < C)
    (he : ∀ᶠ N : ℝ in atTop, ∀ p, |rescaled c N p - (1-p^2*G p)| ≤ p^2*(C*N^(-a)))
    (x : ℝ) :
    Tendsto (fun N => height c N x) atTop (𝓝 (|x| + (∫ p, cos (x*p)*G p) / π)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (g := fun N => 4*√(C*N^(-a))) (.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [h.height_rate hd hh hn ht hm hb hC he] with N hN
    rw [Real.norm_eq_abs]
    exact hN x
  simpa using (((tendsto_rpow_neg_atTop ha).const_mul C).sqrt.const_mul 4)

/-- The wave estimate alone supplies both height measurements, including
their versions in terms of shifted first moments of finite matrices. -/
theorem CommonScaling.moments (H : CommonScaling) (hd : 2 ≤ d)
    (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0) (h : Thermodynamic q c) :
    ∃ G : ℝ → ℝ, Continuous G ∧ Function.Even G ∧ 0 < G 0 ∧
      (∀ p, |1-p^2*G p| ≤ 1) ∧
      (∀ x, Tendsto (fun N => height c N x) atTop (𝓝 (|x| + (∫ p, cos (x*p)*G p) / π))) ∧
      ∀ n : ℝ → ℕ, (∀ᶠ N : ℝ in atTop, 128*N^3 ≤ n N) → ∀ x,
        Tendsto (fun N => finiteMoment q (n N) N x) atTop
          (𝓝 (|x| + (∫ p, cos (x*p)*G p) / π)) := by
  obtain ⟨c',G,hc,hm,he,hp,hb,⟨a,C,ha,hC,hr⟩,_⟩ := H d hd
  have heq : c = c' := h.unique (hc q hh hn ht)
  subst c'
  have hu := h.height_tendsto hd hh hn ht hm.measurable hb ha hC hr
  exact ⟨G,hm,he,hp,hb,hu,fun n hn₀ x => (h.moment_limit hd hh hn ht x hn₀).mpr (hu x)⟩

end Kpz.Headline
