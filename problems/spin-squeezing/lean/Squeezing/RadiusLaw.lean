module

public import Squeezing.RadiusFinite

@[expose] public section

/-!
# The squeezing law for growing averaging windows
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

open Filter DiffuseSpin MixedNoise Mixed
open scoped Topology

theorem error_mono (_ha : Averages A d) (hb : Mixer B Δ K) {s t : ℝ}
    (ht : |s| ≤ |t|) : errorBound N d K s ≤ errorBound N d K t := by
  have hg := zero_le_one.trans (growth_lo hb)
  rw [errorBound,errorBound,window,window]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ht) 3)
      (by positivity)) (by positivity)

variable {n : ℕ → ℕ} {P R : ∀ i, Mat (n i)} {δ t : ℕ → ℝ}

/-- Uniform microscopic hypotheses and the condition on the readout time.
The set of sites may change at every index. -/
structure Run {n : ℕ → ℕ} (P R : ∀ i, Mat (n i)) (δ t : ℕ → ℝ) (Δ K : ℝ) : Prop where
  growing : Tendsto n atTop atTop
  rows : ∀ᶠ i in atTop, Averages (P i) (δ i)
  mixing : ∀ᶠ i in atTop, Mixer (R i) Δ K
  time : Tendsto t atTop atTop
  small : Tendsto (fun i => window (n i) (δ i) (t i)) atTop (𝓝 0)

theorem polarized_of_gain {f : Conjecture.Family}
    (htop : Tendsto t atTop atTop)
    (hr : Maintains f.H (fun _ => 1) t 1)
    (hg : Vanishing (fun i => GraphCost.quench (f.H i) (t i))) :
    polarizedGainWithin f t := by
  intro ε hε
  obtain ⟨q,hq,hw⟩ := hg
  filter_upwards [htop.eventually (eventually_ge_atTop 0),hq.eventually_le_const hε,hw,
    hr _ (half_pos hε),f.growing.eventually (eventually_gt_atTop 0)]
      with i ht hi hw' hu hn
  refine ⟨t i,⟨ht,le_rfl⟩,(GraphCost.witness _ _ _).mp (hw'.mono hi),?_⟩
  intro s hs
  have hm := hu s hs
  rw [pure_output,GraphCost.magnetization_eq] at hm
  let x := expval (jx (f.sites i)) (Protection.schrodinger (f.H i) s (plusX (f.sites i)))
  change (f.sites i:ℝ)^2/4 * (1-ε) ≤ x^2
  have h1 : 1-ε ≤ (2/(f.sites i:ℝ)*x)^2 := by
    change |2/(f.sites i:ℝ)*x - 1| ≤ ε/2 at hm
    nlinarith only [(abs_le.mp hm).1,sq_nonneg (2/(f.sites i:ℝ)*x-1)]
  exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (f.sites i:ℝ)^2/4)).trans_eq
    (by field_simp; ring)

namespace Run
variable (h : Run P R δ t Δ K)
include h

theorem small_error :
    Tendsto (fun i => errorBound (n i) (δ i) K (t i)) atTop (𝓝 0) := by
  simpa only [errorBound,mul_zero] using h.small.const_mul (32*K^2*growth K)

theorem tracking :
    Tracking (fun i => output (H (profile (P i) (R i)) Δ) 1 (t i)) (fun _ => 1)
      (fun i => DiffuseSpin.shear 1 (1-Δ) (t i))
      (fun i => errorBound (n i) (δ i) K (t i)) := by
  refine ⟨?_,Eventually.of_forall fun _ => one_pos,Eventually.of_forall fun _ => le_rfl,?_⟩
  · filter_upwards [h.rows,h.mixing,h.growing.eventually (eventually_ge_atTop 2)]
      with i ha hb hn
    exact finite ha hb hn _
  · simpa only [div_one] using h.small_error

theorem retained :
    Maintains (fun i => H (profile (P i) (R i)) Δ) (fun _ => 1) t 1 := by
  intro ε hε
  filter_upwards [h.rows,h.mixing,h.growing.eventually (eventually_ge_atTop 2),
    h.small_error.eventually_le_const hε] with i ha hb hn he s hs
  have hh : |s| ≤ |t i| := (abs_of_nonneg hs.1).le.trans (hs.2.trans (le_abs_self _))
  exact (finite ha hb hn s).contrast.trans ((error_mono ha hb hh).trans he)

/-- Scalable squeezing in the ordinary transverse plane, with the sharp
coefficient on the indicated time window. -/
theorem law :
    Vanishing (fun i => GraphCost.quench (H (profile (P i) (R i)) Δ) (t i)) ∧
    Tendsto (fun i => t i ^ 2 * Mixed.cost
      (GraphCost.quench (H (profile (P i) (R i)) Δ) (t i))) atTop (𝓝 (4/(1-Δ)^2)) := by
  obtain ⟨i,hi⟩ := h.mixing.exists
  have hr := h.tracking.clock (sub_ne_zero.mpr hi.easy.ne') (fun i => rfl) one_pos
    tendsto_const_nhds h.time
  simpa only [pure_output,one_pow,one_mul] using hr

theorem contrast_limit : Tendsto
    (fun i => magnetization (GraphCost.quench (H (profile (P i) (R i)) Δ) (t i)))
      atTop (𝓝 1) := by
  simpa only [pure_output] using h.tracking.contrast_limit (tendsto_const_nhds (x:=(1:ℝ)))

def family (h : Run P R δ t Δ K) : Conjecture.Family where
  sites := n
  growing := h.growing
  H i := H (profile (P i) (R i)) Δ
  hermitian _ := H_symm _ _

theorem invariant : chargeInvariant h.family := fun _ => H_charge _ _

/-- At the prescribed time the optimum cost tends to zero, while the mean
spin stays close to saturation throughout the preceding interval. -/
theorem polarized : polarizedGainWithin h.family t :=
  polarized_of_gain h.time h.retained h.law.1

end Run

end Squeezing.Radius
