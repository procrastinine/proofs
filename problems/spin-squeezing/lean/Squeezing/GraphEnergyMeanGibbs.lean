module

public import Squeezing.GraphEnergyMeanResponse
public import Squeezing.ProductEnergyGibbs

@[expose] public section

/-!
# The ordered phase of a diffuse easy-plane ferromagnet

Uniform product trial states achieve the exact limiting pressure.
The response estimates now evaluate the original finite-spin Gibbs
traces, including the energy and both components of the order test.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open Filter Layer.Thermal GraphDynamics
open scoped Topology
variable {N : ℕ} {P : Mat N} {c J Jz β m : ℝ}

theorem ferro_symm (J Jz : ℝ) (P : Mat N) :
    (xxz 0 J Jz P).toLinearMap.IsSymmetric :=
  (zero_symm N).sub (scalar_symmetric (V_symmetric (J • P) (J • P) (Jz • P)) (1/2))

theorem score_eq (P : Mat N) (J Jz β : ℝ) :
    coupling P (β*J/2) (β*Jz/2) = ((-β:ℝ):ℂ) • xxz 0 J Jz P := by
  rw [show β*J/2 = β/2*J by ring,show β*Jz/2 = β/2*Jz by ring,coupling_scale,xxz,coupling]
  push_cast
  module

theorem pressure_id (P : Mat N) (J Jz β : ℝ) :
    ProductEnergy.logZ (xxz 0 J Jz P) β =
      (gibbs_density (ferro_symm J Jz P) β).entropy +
      mean (base (xxz 0 J Jz P) β) (coupling P (β*J/2) (β*Jz/2)) := by
  obtain ⟨b,E,he⟩ := eigenbasis _ (ferro_symm J Jz P)
  let : NeZero (2^N) := ⟨by positivity⟩
  rw [ProductEnergy.logZ_eq he,Thermal.gibbs_entropy (ferro_symm J Jz P) he,
    score_eq,mean_scale,base_mean (ferro_symm J Jz P)]
  ring

theorem pressure_lower (h : Regular P c) (hp : Phase (β*J/2) m) (Jz : ℝ) :
    N*pressure (β*J/2) m ≤ ProductEnergy.logZ (xxz 0 J Jz P) β := by
  obtain ⟨b,E,he⟩ := eigenbasis _ (ferro_symm J Jz P)
  let : NeZero (2^N) := ⟨by positivity⟩
  obtain ⟨d,hd⟩ := hp.product_trial h (β*Jz/2)
  change d.entropy + mean _ (coupling P (β*J/2) (β*Jz/2)) = _ at hd
  rw [score_eq,mean_scale] at hd
  rw [ProductEnergy.logZ_eq he]
  linarith only [hd,d.variational he β]

variable {n : ℕ → ℕ} {P : ∀ k, Mat (n k)}

namespace Diffuse
variable (h : Diffuse P c)
include h

theorem equilibrium (hp : Phase (β*J/2) m) (Jz : ℝ) :
    Optimal P (fun k => base (xxz 0 J Jz (P k)) β) (β*J/2) (β*Jz/2) m := by
  intro ε hε
  filter_upwards [h.regular] with k hk
  refine ⟨gibbs_density (ferro_symm _ _ _) β,?_⟩
  rw [←pressure_id]
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ hε.le) (Nat.cast_nonneg _)).trans
    (pressure_lower hk hp Jz)

theorem pressure_limit (hp : Phase (β*J/2) m)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz ≤ J) :
    Tendsto (fun k => ProductEnergy.logZ (xxz 0 J Jz (P k)) β / n k) atTop
      (𝓝 (pressure (β*J/2) m)) := by
  have hu := hp.positive
  have hv : 0 ≤ β*Jz/2 := by positivity
  have he : β*Jz/2+0 ≤ β*J/2 := by linarith only [mul_le_mul_of_nonneg_left hj hβ.le]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.regular,h.sizes.eventually (eventually_gt_atTop 0),
    h.ceiling hp.supports hu.le (neg_product hu.le h.nonneg) (add_zero _).le
      hv (neg_product hv h.nonneg) he (half_pos hε)] with k hk hn hh
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr
    ((le_div_iff₀ hn).mpr (by rw [mul_comm]; exact pressure_lower hk hp Jz)))]
  have hx := hh _ (gibbs_density (ferro_symm J Jz (P k)) β)
  rw [coupling_zero,add_zero,←pressure_id] at hx
  have hl := (div_le_iff₀ hn).mpr (hx.trans_eq (mul_comm _ _))
  linarith only [hl,hε]

theorem plane (hp : Phase (β*J/2) m) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) :
    Tendsto (fun k => gibbs (xxz 0 J Jz (P k)) (planar (n k)) β/(n k:ℝ)^2)
      atTop (𝓝 (m^2)) := by
  have hh := (h.equilibrium hp Jz).planar_limit h hp hc (by positivity)
    (by linarith only [mul_lt_mul_of_pos_left hj hβ])
  exact hh.congr fun k => by rw [base_mean (ferro_symm _ _ _)]

theorem axial (hp : Phase (β*J/2) m) (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) :
    Tendsto (fun k => gibbs (xxz 0 J Jz (P k)) ((jz (n k))^2) β/(n k:ℝ)^2)
      atTop (𝓝 0) := by
  have hh := (h.equilibrium hp Jz).charge_limit h hp (by positivity)
    (by linarith only [mul_lt_mul_of_pos_left hj hβ])
  exact hh.congr fun k => by rw [base_mean (ferro_symm _ _ _)]

theorem energy (hp : Phase (β*J/2) m) (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz ≤ J) :
    Tendsto (fun k => gibbs (xxz 0 J Jz (P k)) (xxz 0 J Jz (P k)) β / n k)
      atTop (𝓝 (-J*m^2/2)) := by
  have hh := ((h.equilibrium hp Jz).energy_limit h hp (by positivity)
    (by linarith only [mul_le_mul_of_nonneg_left hj hβ.le])).div_const (-β)
  rw [show β*J/2*m^2/(-β) = -J*m^2/2 by field_simp] at hh
  exact hh.congr fun k => by
    rw [score_eq,mean_scale,base_mean (ferro_symm _ _ _),div_right_comm,
      mul_div_cancel_left₀ _ (neg_ne_zero.mpr hβ.ne')]

theorem product_match (hp : Phase (β*J/2) m) (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz ≤ J) :
    let H := fun k => xxz 0 J Jz (P k)
    Tendsto (fun k => (mean (Mixed.state (n k) (2*m) 0) (H k) - gibbs (H k) (H k) β)/n k)
      atTop (𝓝 0) := by
  have hh := (tendsto_const_nhds (x := -J*m^2/2)).sub (h.energy hp hβ hz hj)
  rw [sub_self] at hh
  refine hh.congr' ?_
  filter_upwards [h.regular,h.sizes.eventually (eventually_gt_atTop 0)] with k hk hn
  rw [product_energy hk,sub_div]
  congr 1
  field_simp
  ring

end Diffuse

theorem ordered_of_limits (f : Conjecture.Family) (hm : 0 ≤ m)
    (hp : Tendsto (fun k => gibbs (f.H k) (planar (f.sites k)) β / (f.sites k:ℝ)^2)
      atTop (𝓝 (m^2)))
    (hq : Tendsto (fun k => gibbs (f.H k) ((jz (f.sites k))^2) β / (f.sites k:ℝ)^2)
      atTop (𝓝 0)) :
    ordered f β ↔ 0 < m := by
  have hn : ∀ᶠ k in atTop, (0:ℝ) < f.sites k :=
    ((tendsto_natCast_atTop_atTop.comp f.growing : Tendsto (fun k => (f.sites k:ℝ))
      atTop atTop).eventually (eventually_gt_atTop 0))
  constructor
  · rintro ⟨⟨s,hs,h⟩,_⟩
    have hh : s ≤ m^2 := by
      apply ge_of_tendsto hp
      filter_upwards [hn,h] with k hk hu
      exact (le_div_iff₀ (by positivity : 0 < (f.sites k:ℝ)^2)).mpr hu
    exact lt_of_le_of_ne hm (by intro h0; rw [←h0] at hh; nlinarith)
  intro h
  have hh := sq_pos_of_pos h
  refine ⟨⟨m^2/2,half_pos hh,?_⟩,hq⟩
  filter_upwards [hn,hp.eventually (lt_mem_nhds (half_lt_self hh))] with k hk hu
  exact ((lt_div_iff₀ (by positivity : 0 < (f.sites k:ℝ)^2)).mp hu).le

theorem Diffuse.ordered_iff {f : Conjecture.Family} {T : ∀ k, Mat (f.sites k)}
    (h : Diffuse T c) (he : ∀ k, f.H k = xxz 0 J Jz (T k))
    (hc : 0 < c) (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) :
    ordered f β ↔ 4 < β*J := by
  obtain ⟨m,hp⟩ := phase_exists (half_pos (mul_pos hβ (hz.trans_lt hj)))
  have hx := h.plane hp hc hβ hz hj
  have hq := h.axial hp hβ hz hj
  simp_rw [←he] at hx hq
  rw [ordered_of_limits f hp.bounds.1 hx hq,hp.ordered_iff]
  constructor <;> intro <;> linarith

end Squeezing.GraphEnergy.MeanField
