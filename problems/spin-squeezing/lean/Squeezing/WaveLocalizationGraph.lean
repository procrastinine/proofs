module

public import Squeezing.WaveLocalizationPair

@[expose] public section

/-!
# Localization of a nonnegative Hamiltonian wave on a graph
-/

noncomputable section
namespace Squeezing.WaveLocalization
open Finset

open DiffuseSpin (len len_scale len_abs len_mono)
variable {ι : Type*} [Fintype ι] [PseudoMetricSpace ι]
variable {H d σ δ K t : ℝ} {A C L : Operator ι}

theorem Decay.entry_le (g : Growth ι H d) (h : Decay A K d σ)
    (hk : 0 ≤ K) (hs : 0 < σ) (i j : ι) :
    |entry A i j| ≤ K*kernel (d+σ) i j := by
  apply (h i j).trans
  apply mul_le_mul_of_nonneg_left _ hk
  exact Real.rpow_le_rpow_of_nonpos (radius_pos le_rfl j i)
    (max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left zero_le_one))
    (neg_nonpos.mpr (add_nonneg g.degree hs.le))

theorem Decay.norm (g : Growth ι H d) (h : Decay A K d σ)
    (hk : 0 ≤ K) (hs : 0 < σ) : ‖A‖ ≤ K*volume H d (d+σ) := by
  have hv := g.schur (lt_add_of_pos_right d hs)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hk hv.positive)
  intro v
  let u := fun j => |v j|
  have he (i) : |A v i| ≤ K*(∑ j, kernel (d+σ) i j*u j) := by
    rw [apply_eq,mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun j _ => ?_
    rw [abs_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.entry_le g hk hs i j) (abs_nonneg _)
  apply (len_mono he).trans
  rw [len_scale,abs_of_nonneg hk,mul_assoc]
  have hh := hv.estimate u
  rw [show len u = ‖v‖ from len_abs (fun i => v i)] at hh
  exact mul_le_mul_of_nonneg_left hh hk

namespace Pair

def site : (ι ⊕ ι) → ι := Sum.elim id id

local instance coords : PseudoMetricSpace (ι ⊕ ι) :=
  PseudoMetricSpace.induced site inferInstance

omit [Fintype ι] in
theorem site_distance (i j : ι ⊕ ι) : dist i j = dist (site i) (site j) := rfl

theorem growth (g : Growth ι H d) : Growth (ι ⊕ ι) (2*H) d := by
  refine ⟨mul_nonneg (by norm_num) g.constant,g.degree,?_⟩
  intro x R hR
  have hh := g.balls (site x) R hR
  rw [natCast_card_filter] at hh
  rw [natCast_card_filter,Fintype.sum_sum_type,mul_assoc,two_mul]
  exact add_le_add hh hh

theorem decay (hC : Decay C K d σ) (hL : Decay L K d σ) (hk : 0 ≤ K) :
    Decay (generator C L) K d σ := by
  rintro (i|i) (j|j)
  · rw [entry,unit_y,generator_apply,z_join,map_zero,join_left,PiLp.zero_apply,abs_zero]
    positivity
  · rw [entry,unit_z,generator_apply,z_join,join_left]
    exact hC i j
  · rw [entry,unit_y,generator_apply,y_join,join_right,PiLp.neg_apply,abs_neg]
    exact hL i j
  rw [entry,unit_z,generator_apply,y_join,map_zero,neg_zero,join_right,PiLp.zero_apply,abs_zero]
  positivity

def speed (H K d σ : ℝ) := 1+K*volume H d (d+σ)

theorem speed_ge (hc : 0 ≤ H) (hk : 0 ≤ K) (hs : 0 < σ) :
    1 ≤ speed H K d σ :=
  le_add_of_nonneg_right (mul_nonneg hk (volume_nonneg hc (lt_add_of_pos_right _ hs)))

theorem graph_stable (g : Growth ι H d) (hC : C.IsPositive) (hL : L.IsPositive)
    (hc : Decay C K d σ) (hl : Decay L K d σ) (hk : 0 ≤ K) (hs : 0 < σ)
    (ht : 0 ≤ t) :
    ‖wave (generator C L) t‖ ≤ speed H K d σ * (1+t) := by
  have hh := speed_ge (d:=d) g.constant hk hs
  have he : K*volume H d (d+σ) ≤ speed H K d σ := le_add_of_nonneg_left zero_le_one
  have hv := stable hC hL ((hc.norm g hk hs).trans he) ((hl.norm g hk hs).trans he)
    (one_pos.trans_le hh) ht
  exact hv.trans (by linarith only [hh])

/-- With the two coordinates of each site at distance zero, the
growth constant doubles and the dimension stays unchanged. No lower
bound on either nonnegative quadratic form is needed. -/
theorem localized (g : Growth ι H d) (hC : C.IsPositive) (hL : L.IsPositive)
    (hc : Decay C K d σ) (hl : Decay L K d σ) (hk : 0 ≤ K)
    (hδ : 0 < δ) (hu : δ ≤ 1) (hs : δ < σ) (ht : 0 ≤ t) :
    DiffuseSpin.Schur (fun i j => |entry (wave (generator C L) t) i j|)
      (prefactor (2*H) d σ δ K (speed H K d σ) * (1+t)^(1+d/δ)) := by
  have hp := hδ.trans hs
  exact localization (growth g) (decay hc hl hk) hk hδ hu hs
    (zero_le_one.trans (speed_ge g.constant hk hp))
    (fun _ => graph_stable g hC hL hc hl hk hp) ht

end Pair
end Squeezing.WaveLocalization
