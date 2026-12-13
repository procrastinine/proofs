module

public import Quench.Potts.Columns.Comparison

/-!
# Infinite-volume thermal pairs with a finite-ring error estimate

The finite-ring traces form a Cauchy sequence for every nonnegative
inverse temperature. A single strictly subunit trace ratio
at length n supplies both the cost of a finite exterior and the spatial
decay of a centred pair. That ratio is independent of the thermal angle.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Spatial

open Matrix Filter Topology

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {t u F G : ℝ} {f g : C → ℝ} {n j N : ℕ}

def line (e t u : ℝ) (f g : C → ℝ) (j : ℕ) :=
  atTop.limUnder (read e t u f g j)

theorem exterior_vanish {r : ℝ} (hr : 0 ≤ r) (hs : r < 1)
    (hn : 0 < n) (j : ℕ) (H : ℝ) :
    Tendsto (fun N : ℕ => 2 * r ^ ((N-j)/n) * H) atTop (𝓝 0) := by
  have hv : Tendsto (fun N : ℕ => (N-j)/n) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (j+k*n)] with N hN
    exact (Nat.le_div_iff_mul_le hn).mpr (by omega)
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hs).comp hv
  simpa [Function.comp_def] using (h.const_mul 2).mul_const H

theorem line_cauchy (ht : 0 ≤ t) (hu : 0 ≤ u) (e : ℝ) (f g : C → ℝ) (j : ℕ) :
    CauchySeq (read e t u f g j) := by
  obtain ⟨n,hn,hs⟩ := ((eventually_gt_atTop 0).and
    (detect C (add_nonneg ht hu) e zero_lt_one)).exists
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun c => |f c|) univ_nonempty
  obtain ⟨b,_,hb⟩ := exists_max_image univ (fun c => |g c|) univ_nonempty
  have hv := exterior_vanish (ratio_nonneg C (add_nonneg ht hu) e hn) hs hn j (|f a| * |g b|)
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hv.eventually_lt_const (half_pos hε))
  refine ⟨max (j+n) k, fun N hN M hM => ?_⟩
  rw [Real.dist_eq]
  refine (read_compare ht hu e (abs_nonneg _) (abs_nonneg _)
    (fun c => ha c (mem_univ _)) (fun c => hb c (mem_univ _)) hn
    ((le_max_left _ _).trans hN) ((le_max_left _ _).trans hM)).trans_lt ?_
  exact (add_lt_add (hk N ((le_max_right _ _).trans hN))
    (hk M ((le_max_right _ _).trans hM))).trans_eq (add_halves ε)

theorem line_tendsto (ht : 0 ≤ t) (hu : 0 ≤ u) (e : ℝ) (f g : C → ℝ) (j : ℕ) :
    Tendsto (read e t u f g j) atTop (𝓝 (line e t u f g j)) :=
  tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.mp (line_cauchy ht hu e f g j))

theorem line_error (ht : 0 ≤ t) (hu : 0 ≤ u) (e : ℝ)
    (hF : 0 ≤ F) (hG : 0 ≤ G) (hf : ∀ c, |f c| ≤ F) (hg : ∀ c, |g c| ≤ G)
    (hn : 0 < n) (hs : ratio C e (t+u) n < 1) (hN : j+n ≤ N) :
    |read e t u f g j N - line e t u f g j| ≤
      2 * ratio C e (t+u) n ^ ((N-j)/n) * (F*G) := by
  have hv := exterior_vanish (ratio_nonneg C (add_nonneg ht hu) e hn) hs hn j (F*G)
  have hl := line_tendsto ht hu e f g j
  have hw := hv.const_add (2 * ratio C e (t+u) n ^ ((N-j)/n) * (F*G))
  rw [add_zero] at hw
  refine le_of_tendsto_of_tendsto (hl.const_sub _).abs hw ?_
  filter_upwards [eventually_ge_atTop (j+n)] with M hM
  exact read_compare ht hu e hF hG hf hg hn hN hM

theorem line_decay (ht : 0 ≤ t) (hu : 0 ≤ u) (e : ℝ)
    (hF : 0 ≤ F) (hG : 0 ≤ G) (hf : ∀ c, |f c| ≤ F) (hg : ∀ c, |g c| ≤ G)
    (hc : ∑ c, f c = 0) (hn : 0 < n) (hs : ratio C e (t+u) n < 1) (j : ℕ) :
    |line e t u f g j| ≤ ratio C e (t+u) n ^ (j/n) * (F*G) := by
  have hv := exterior_vanish (ratio_nonneg C (add_nonneg ht hu) e hn) hs hn j (F*G)
  have hl := line_tendsto ht hu e f g j
  have hw := hv.add_const (ratio C e (t+u) n ^ (j/n) * (F*G))
  rw [zero_add] at hw
  refine le_of_tendsto_of_tendsto hl.abs hw ?_
  filter_upwards [eventually_ge_atTop (j+n)] with N hN
  exact read_decay ht hu e hF hG hf hg hc hn hs hN

end Quench.Potts.Spatial
