module

public import Squeezing.GraphEnergyThermalGraph
public import Squeezing.GraphEnergyTorusPower

@[expose] public section

/-!
# Exact Gibbs matching for the easy-plane power law below the dimension

The inverse temperature has to diverge for matching even in energy
density. For all sufficiently large sizes the exact matching inverse
temperature exists, is finite and is unique.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Torus
open Finset

open ChainOperators GuardHilbert GraphDynamics Filter Conjecture
open scoped Topology

variable {d : ℕ} {n L : ℕ → ℕ} {p J Jz : ℝ} {K : ∀ k, Op (n k+2)}

section Labeled
variable [∀ k, NeZero (L k)]

theorem Magnet.thermal (h : Magnet d p J Jz K)
    (e : ∀ k, Fin (n k+2) ≃ Point d (L k)) (hk : ∀ᶠ k in atTop, 0 ≤ K k) :
    ∃ c C A : ℝ, Thermal.Family (N:=fun k => n k+2) (interaction e p J Jz K)
      c C ((J-Jz)/2) (fun k => A*strengths e p J Jz k)
        (fun k => -offset (n k+2) J) := by
  obtain ⟨b,hb,hg⟩ := h.graphs e
  have ht := strength_limit e h.size h.dim h.exponent h.range h.axial h.easy.le
    (by norm_num : (0:ℝ)<1) (by linarith only [h.range])
  refine ⟨b.δ/2,Thermal.upperScale b,Thermal.errorScale b,
    tendsto_atTop_mono (fun k => Nat.le_add_right _ 2) h.size,?_,?_⟩
  · filter_upwards [hg.bonds,hk] with k ha hK
    have he := Thermal.xxz_control (p:=b) (P:=profile (e k) p) (Jz:=Jz)
      (by rw [hb]; exact ha) (by rw [hb]; exact h.easy) hK
    rw [hb] at he
    exact he
  simpa only [Nat.cast_add,Nat.cast_ofNat,OAT.particles,Real.rpow_one,
    mul_div_assoc,mul_zero] using ht.const_mul (Thermal.errorScale b)

theorem Magnet.matched (h : Magnet d p J Jz K)
    (e : ∀ k, Fin (n k+2) ≃ Point d (L k)) (hk : ∀ᶠ k in atTop, 0 ≤ K k) :
    let H := interaction e p J Jz K
    ∃ β : ℕ → ℝ, Tendsto β atTop atTop ∧
      ∀ᶠ k in atTop, 0 < β k ∧ gibbs (H k) (H k) (β k) = expval (H k) (plusX (n k+2)) := by
  obtain ⟨_,_,_,f⟩ := h.thermal e hk
  obtain ⟨_,_,_,_,_,he⟩ := h.exchange
  exact f.matched (he.mono fun _ hx => Thermal.xxz_charge hx.1 _ _ _)

end Labeled

theorem power_thermal (hd : 0 < d) (hp : 0 ≤ p) (hr : p < d)
    (hz : 0 ≤ Jz) (hJ : Jz < J) :
    ∃ c C A : ℝ, Thermal.Family (N:=fun k => extra d k+2) (power hd p J Jz)
      c C ((J-Jz)/2) (fun k => A*strengths (label hd) p J Jz k)
        (fun k => -offset (extra d k+2) J) :=
  (Magnet.zero (extra_top hd) hd hp hr hz hJ).thermal (label hd) (Eventually.of_forall fun _ => le_rfl)

theorem exact_matching (hd : 0 < d) (hp : 0 ≤ p) (hr : p < d)
    (hz : 0 ≤ Jz) (hJ : Jz < J) :
    let H := power hd p J Jz
    ∃ β : ℕ → ℝ, Tendsto β atTop atTop ∧
      ∀ᶠ k in atTop, 0 < β k ∧ gibbs (H k) (H k) (β k) = expval (H k) (plusX (extra d k+2)) :=
  (Magnet.zero (extra_top hd) hd hp hr hz hJ).matched (label hd) (Eventually.of_forall fun _ => le_rfl)

theorem thermal_equivalences (hd : 0 < d) (hp : 0 ≤ p) (hr : p < d)
    (hz : 0 ≤ Jz) (hJ : Jz < J) {β : ℕ → ℝ} (hb : ∀ᶠ k in atTop, 0 ≤ β k) :
    let H := power hd p J Jz
    let N := fun k => extra d k+2
    (Tendsto (fun k => (gibbs (H k) (H k) (β k) -
      expval (H k) (plusX (N k))) / N k) atTop (𝓝 0) ↔ Tendsto β atTop atTop) ∧
    (Tendsto (fun k => gibbs (H k) ((Thermal.planeError (N k))^2) (β k))
      atTop (𝓝 0) ↔ Tendsto β atTop atTop) ∧
    (Tendsto (fun k => (Thermal.gibbs_density (power_symmetric hd p J Jz k) (β k)).entropy / N k)
      atTop (𝓝 0) ↔ Tendsto β atTop atTop) := by
  obtain ⟨_,_,_,f⟩ := power_thermal hd hp hr hz hJ
  exact ⟨f.energy_iff,f.saturation,f.entropy_iff (power_symmetric hd p J Jz) hb⟩

end Squeezing.GraphEnergy.Torus
