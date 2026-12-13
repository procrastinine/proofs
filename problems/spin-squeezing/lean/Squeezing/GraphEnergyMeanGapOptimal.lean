module

public import Squeezing.GraphEnergyMeanWeakGap

@[expose] public section

/-!
# Concentration under a weakening spectral gap

Near optimality needs an error small compared to the gap times the
number of sites. The full Gibbs state and the energy-preserving orbit
of the self-consistent product attain the comparison level exactly.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open Filter Layer.Thermal GraphDynamics
open scoped Topology
variable {n : ℕ → ℕ} {P S : ∀ k, Mat (n k)} {c M : ℕ → ℝ}
  {σ : ∀ k, Op (n k)} {u v m β J Jz : ℝ}

def GapOptimal (P : ∀ k, Mat (n k)) (c : ℕ → ℝ) (ρ : ∀ k, Op (n k)) (u v m : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∃ d : Density (ρ k),
    n k*(pressure u m-c k*ε) ≤ d.entropy + mean (ρ k) (coupling (P k) u v)

theorem radius_to_mean (hd : ∀ᶠ k in atTop, Density (σ k))
    (hn : Tendsto (fun k => (n k:ℝ)) atTop atTop)
    (hs : Tendsto (fun k => mean (σ k) ((radiusError (n k) m)^2)/(n k:ℝ)^4) atTop (𝓝 0)) :
    Tendsto (fun k => mean (σ k) (planar (n k))/(n k:ℝ)^2) atTop (𝓝 (m^2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hd,hn.eventually (eventually_gt_atTop 0),
    hs.eventually_lt_const (sq_pos_of_pos hε)] with k d hN hk
  rw [Real.dist_eq]
  apply (sq_lt_sq₀ (abs_nonneg _) hε.le).mp
  rw [sq_abs]
  apply lt_of_le_of_lt _ hk
  have hh := mean_variance d.positive d.trace (radiusError_symm (n k) m)
  rw [radiusError,mean_sub,mean_scale,mean_one d.trace,mul_one] at hh
  unfold radiusError
  field_simp
  exact hh

namespace GapOptimal
variable (h : GapOptimal P c σ u v m) (g : WeakGap P S c M)
include h g

theorem optimal : Optimal P σ u v m := by
  intro ε hε
  filter_upwards [g.data,h ε hε] with k hk hx
  obtain ⟨d,hd⟩ := hx
  exact ⟨d,(mul_le_mul_of_nonneg_left (sub_le_sub le_rfl
    (mul_le_of_le_one_left hε.le hk.upper)) (Nat.cast_nonneg _)).trans hd⟩

theorem spin_concentration (hm : Phase u m) (hv : 0 ≤ v) (hu : v < u) :
    Tendsto (fun k => mean (σ k) ((spinError (n k) m)^2)/(n k:ℝ)^4) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨t,ht,hs⟩ := g.tilts hm hv hu (show 0 < ε/4 by positivity)
  let K := Real.log 2+5*localNorm u v
  have hh := g.volume.const_mul (K/t)
  rw [mul_zero] at hh
  filter_upwards [g.data,g.growing.eventually (eventually_gt_atTop 0),
    hs,h (t*(ε/4)) (by positivity),hh.eventually_lt_const (half_pos hε)] with k hk hn ha hd hK
  have hc := hk.positive
  have hN : (0:ℝ) < n k := by exact_mod_cast hn
  obtain ⟨d,hd⟩ := hd
  have hp := ha (t*c k) (abs_of_pos (mul_pos ht hc))
  have hm' := ha (-(t*c k)) (by rw [abs_neg,abs_of_pos (mul_pos ht hc)])
  have hx := spin_variance_bound (G:=coupling (P k) u v) d (V_symmetric _ _ _) (V_band _ _ _)
    hn hm.bounds.1 hm.bounds.2 (mul_pos ht hc) (coupling_bound hk.regular le_rfl u v)
    hp hm' (δ:=ε/2) (by linarith only [hd])
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (spin_variance_pos d m) (by positivity))]
  rw [show K/t*(1/(n k*c k)) = K/(n k*(t*c k)) by field_simp] at hK
  apply hx.trans_lt
  change ε/2 + K/(n k*(t*c k)) < ε
  linarith only [hK]

theorem radius_concentration (hm : Phase u m) (hv : 0 ≤ v) (hu : v < u) :
    Tendsto (fun k => mean (σ k) ((radiusError (n k) m)^2)/(n k:ℝ)^4) atTop (𝓝 0) :=
  radius_via_spin (h.optimal g).density g.diffuse.sizes (h.spin_concentration g hm hv hu)
    ((h.optimal g).charge_limit g.diffuse hm hv hu)

theorem loss_concentration (hm : Phase u m) (hv : 0 ≤ v) (hu : v < u) :
    Tendsto (fun k => mean (σ k) (((lossError (n k) m)^2)^2)/(n k:ℝ)^4) atTop (𝓝 0) :=
  loss_via_spin (h.optimal g).density g.diffuse.sizes hm.bounds.1 (h.spin_concentration g hm hv hu)

theorem plane (hm : Phase u m) (hv : 0 ≤ v) (hu : v < u) :
    Tendsto (fun k => mean (σ k) (planar (n k))/(n k:ℝ)^2) atTop (𝓝 (m^2)) :=
  radius_to_mean (h.optimal g).density g.diffuse.sizes (h.radius_concentration g hm hv hu)

end GapOptimal

end Squeezing.GraphEnergy.MeanField
