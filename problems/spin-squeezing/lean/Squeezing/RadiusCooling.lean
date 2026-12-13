module

public import Squeezing.RadiusEntropy
public import Squeezing.RadiusMatched

@[expose] public section

/-!
# Divergence of the inverse temperature at matched energy
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

open GraphEnergy.Thermal Mixed MixedNoise HybridGibbs Filter
open scoped Topology

theorem finite_cooling (ha : Averages A d) (hb : Mixer B Δ K) (hn : 0 < N)
    {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ v : Space N, expval (deficit N) v ≤ C * singletCost (profile A 1) v)
    {u β b : ℝ} (hu : 0 ≤ u) (hp : 0 ≤ β) (hβ : β ≤ b)
    (he : gibbs (H (profile A B) Δ) (H (profile A B) Δ) β =
      expval (H (profile A B) Δ) (plusX N)) :
    dilute (4*b*K) - dilute (u/2) ≤
      u*((2*C+2*K)*(4*K*d)) + Real.log (N+1)/(N:ℝ) + b*4*K*d := by
  have hs := gibbs_density (H_symm (profile A B) Δ) β
  have hn' : (0:ℝ) < N := by positivity
  have hd := ha.positive
  have hk := hb.positive
  have hx := shortfall_bound ha hb hn hc h hs
    ((Velocity.Pointer.base_mean (H_symm _ _) _ _).trans he).le
  have hy := dilute_decreasing.antitone
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ (by norm_num : (0:ℝ) ≤ 4))
      hk.le)
  apply le_of_mul_le_mul_left _ hn'
  rw [mul_add,mul_add,mul_div_cancel₀ _ hn'.ne']
  linarith only [entropy_below ha hb hp he,entropy_above hs hn hu,
    mul_le_mul_of_nonneg_left hx hu,mul_le_mul_of_nonneg_left hy hn'.le,
    mul_le_mul_of_nonneg_right hβ (by positivity : 0 ≤ 4*K*((N:ℝ)*d))]

theorem log_size {n : ℕ → ℕ} (h : Tendsto n atTop atTop) :
    Tendsto (fun i => Real.log (n i+1)/(n i:ℝ)) atTop (𝓝 0) := by
  have hn : Tendsto (fun i => (n i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h
  have ht : Tendsto (fun i => (n i:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) hn
  have hh := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have hx := hh.mul ((hn.const_div_atTop 1).const_add 1)
  rw [zero_mul] at hx
  apply hx.congr'
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  change Real.log (n i+1)/((n i:ℝ)+1)*(1+1/(n i:ℝ)) = _
  field_simp

variable {n : ℕ → ℕ} {P R : ∀ i, Mat (n i)} {δ t C : ℕ → ℝ}

/-- The product-energy Gibbs state at the same sizes is asymptotically
cold, even when the exchange comparison deteriorates with volume. -/
theorem Run.cooling (h : Run P R δ t Δ K) (hc : Comparison P δ C)
    {β : ℕ → ℝ} (hm : Matched (fun i => H (profile (P i) (R i)) Δ) β) :
    Tendsto β atTop atTop := by
  obtain ⟨_,hb⟩ := h.mixing.exists
  have hk := hb.positive
  apply tendsto_atTop.2
  intro b
  let s := max b 0
  have hs := le_max_right b (0:ℝ)
  let u := 2*(4*s*K+1)
  have hu : 0 ≤ u := by unfold u s; positivity
  have hd := sub_pos.mpr (dilute_decreasing (show 4*s*K < u/2 by unfold u; linarith))
  have he := (((h.small_static hc).const_mul u).add (log_size h.growing)).add
    (h.small_weight.const_mul (s*4*K))
  simp only [mul_zero,add_zero] at he
  filter_upwards [h.rows,h.mixing,h.growing.eventually (eventually_gt_atTop 0),
    hc.bound,hm,he.eventually (gt_mem_nhds hd)] with i ha hb' hn hi hm' he'
  by_contra! hl
  exact (not_lt.mpr (finite_cooling ha hb' hn hi.1 hi.2 hu hm'.1.le
    (hl.le.trans (le_max_left b 0)) hm'.2.1)) he'

theorem Run.order (h : Run P R δ t Δ K) (hc : Comparison P δ C) :
    ∃ β, Matched (fun i => H (profile (P i) (R i)) Δ) β ∧ Tendsto β atTop atTop ∧
      Saturated (fun i => H (profile (P i) (R i)) Δ) β := by
  obtain ⟨β,hβ⟩ := h.matched
  exact ⟨β,hβ,h.cooling hc hβ,h.saturation hc hβ⟩

namespace Lattice

theorem order {D a r : ℕ} (hd : 0 < D) (hr : r ≤ a) (hs : a + 3 < 2*r)
    (hc : 2*(a-r) < D*r) (hΔ : Δ < 1) :
    ∃ β, Matched (fun i => H (bonds D a r i) Δ) β ∧ Tendsto β atTop atTop ∧
      Saturated (fun i => H (bonds D a r i) Δ) β :=
  (run hd (w:=1) (by decide) hr hs hΔ).order (comparison (by omega) hr hc)

end Lattice

end Squeezing.Radius
