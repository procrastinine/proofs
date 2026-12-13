module

public import Squeezing.GraphEnergyTorusThermal
public import Squeezing.GraphEnergyMeanGibbs

@[expose] public section

/-!
# The finite-temperature transition for the normalized periodic power law

For every exponent strictly below the spatial dimension the ordered
side is β J > 4. The mixed product with polarization p solving
p = tanh(β J p/4) has the Gibbs energy density. The pure product
requires cooling, in agreement with the separate exact matching theorem.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Torus
open Finset

open ChainOperators GraphDynamics Conjecture GuardHilbert HybridGibbs Filter MeanField
open scoped Topology

variable {d : ℕ} {p J Jz β m : ℝ}

theorem diffuse {n L : ℕ → ℕ} [∀ k, NeZero (L k)]
    (e : ∀ k, Fin (n k+2) ≃ Point d (L k)) (hn : Tendsto n atTop atTop)
    (hd : 0 < d) (hp : 0 ≤ p) (hr : p < d) :
    Diffuse (n:=fun k => n k+2) (fun k => profile (e k) p) (gap d p) := by
  have he (k) := regular (e k) hd (side_two (e k)) hp hr
  refine Diffuse.of_pointwise (tendsto_atTop_mono (fun k => Nat.le_add_right _ 2) hn)
    (gap_pos hd hr).le (Eventually.of_forall he) ?_
  have ht := strength_limit e hn hd hp hr (le_refl (0:ℝ)) zero_le_one
    (by norm_num : (0:ℝ)<1) (by linarith only [hr])
  simp only [Real.rpow_one,strengths,OAT.particles] at ht
  apply squeeze_zero (fun k => div_nonneg (frob_nonneg _) (Nat.cast_nonneg _)) _ ht
  intro k
  rw [Nat.cast_add,Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [(he k).cost_formula (by omega) (gap_lt d p).le zero_le_one le_rfl]
  linarith only [frob_nonneg (profile (e k) p)]

theorem ordered_iff (hd : 0 < d) (hp : 0 ≤ p) (hr : p < d)
    (hz : 0 ≤ Jz) (hJ : Jz < J) (hβ : 0 < β) :
    ordered (series hd p J Jz) β ↔ 4 < β*J :=
  Diffuse.ordered_iff (f:=series hd p J Jz)
    (T:=fun k => profile (label hd k) p) (diffuse (label hd) (extra_top hd) hd hp hr)
    (J:=J) (Jz:=Jz) (fun _ => rfl) (gap_pos hd hr) hβ hz hJ

theorem gibbs_limits (hd : 0 < d) (hp : 0 ≤ p) (hr : p < d)
    (hz : 0 ≤ Jz) (hJ : Jz < J) (hβ : 0 < β) (hm : Phase (β*J/2) m) :
    let H := power hd p J Jz
    let N := fun k => extra d k+2
    Tendsto (fun k => ProductEnergy.logZ (H k) β/N k) atTop
      (𝓝 (Layer.Thermal.pressure (β*J/2) m)) ∧
    Tendsto (fun k => gibbs (H k) (H k) β/N k) atTop (𝓝 (-J*m^2/2)) ∧
    Tendsto (fun k => gibbs (H k) (planar (N k)) β/(N k:ℝ)^2) atTop (𝓝 (m^2)) ∧
    Tendsto (fun k => gibbs (H k) ((jz (N k))^2) β/(N k:ℝ)^2) atTop (𝓝 0) ∧
    Tendsto (fun k => (Mixed.mean (Mixed.state (N k) (2*m) 0) (H k) -
      gibbs (H k) (H k) β)/N k) atTop (𝓝 0) := by
  have f := diffuse (label hd) (extra_top hd) hd hp hr
  exact ⟨f.pressure_limit hm hβ hz hJ.le,f.energy hm hβ hz hJ.le,
    f.plane hm (gap_pos hd hr) hβ hz hJ,f.axial hm hβ hz hJ,
    f.product_match hm hβ hz hJ.le⟩

theorem polarization (hd : 0 < d) (hp : 0 ≤ p) (hr : p < d)
    (hz : 0 ≤ Jz) (hJ : Jz < J) (hβ : 0 < β)
    (ho : ordered (series hd p J Jz) β) :
    let H := power hd p J Jz
    let N := fun k => extra d k+2
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ Real.tanh (β*J*s/4) = s ∧
      Tendsto (fun k => gibbs (H k) (planar (N k)) β/(N k:ℝ)^2) atTop (𝓝 (s^2/4)) ∧
      Tendsto (fun k => (Mixed.mean (Mixed.state (N k) s 0) (H k) -
        gibbs (H k) (H k) β)/N k) atTop (𝓝 0) := by
  obtain ⟨m,hm⟩ := phase_exists (half_pos (mul_pos hβ (hz.trans_lt hJ)))
  have hu := (ordered_iff hd hp hr hz hJ hβ).mp ho
  have hm' := hm.ordered_iff.mpr (by linarith only [hu])
  obtain ⟨_,_,ha,_,he⟩ := gibbs_limits hd hp hr hz hJ hβ hm
  refine ⟨2*m,by positivity,by linarith only [hm.bounds.2],?_,?_,he⟩
  · rw [show β*J*(2*m)/4 = β*J/2*m by ring,hm.fixed]
  rw [show (2*m)^2/4=m^2 by ring]
  exact ha

end Squeezing.GraphEnergy.Torus
