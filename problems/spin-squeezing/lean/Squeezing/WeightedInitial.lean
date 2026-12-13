module

public import Squeezing.WeightedLab
public import Squeezing.GraphEnergyUniformTransport

@[expose] public section

/-!
# Quench estimates that stay bounded at shot-noise polarization
-/

noncomputable section
namespace Squeezing.WeightedTorque
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
variable {N : ℕ} {σ L R A B G T : Op N} {x s t b z C K : ℝ}

open Layer.Thermal GraphDynamics
open GraphEnergy.Sharp (strength limit rate)
variable {P : Mat N} {J Jz β c m M : ℝ}
open DiffuseSpin (output product_density system_charge system_reflection iso_rot ferro_system)
open ProductCost (Action Transfer)

open GraphEnergy.Sharp (initialRate reserve reduced)

def inputCost (J Jz β c : ℝ) := prefactor J Jz β c (9*(β*J/2)+6)

def inputPrice (J Jz β c : ℝ) := 8*inputCost J Jz β c/|J-Jz|

theorem input_pos (hj : Jz < J) (hu : 0 < β*J/2) (hc : 0 < c) :
    0 < inputPrice J Jz β c := by
  have hd : 0 < J-Jz := sub_pos.mpr hj
  have hx : 0 < inputCost J Jz β c := prefactor_pos hj hu hc (by positivity)
  unfold inputPrice
  positivity

theorem initial_bound (h : Regular P 0) (hg : Gap P c) (hc : 0 < c)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β) (hm : Phase (β*J/2) m) (hp : 0 < m)
    (hn : 0 < N) {U : Op N} (hu : U ∈ unitary (Op N)) (he : Commute U (xxz 0 J Jz P)) :
    let B := xxz 0 J Jz (P-uniform N)
    let ρ := evolve U (state N (2*m) 0)
    rms ρ (torque B (jx N)) ≤ inputCost J Jz β c * initialRate P (2*m) ∧
    rms ρ (torque B (jy N)) ≤ inputCost J Jz β c * initialRate P (2*m) := by
  obtain ⟨L,⟨d⟩,hl⟩ := Sharp.discount_transport h hz hj hβ hm hp hu he
  have hd := Sharp.initial_discount h hg hc hz hj hβ hm hp hn
  have hv := Sharp.reduced_le hβ hm.positive (Sharp.reserve_pos N (2*m))
  have hD (z) (hz' : |z| ≤ strength J Jz β c) := hd.capped_fields hz'
  have hx : (jx N).toLinearMap.IsSymmetric := fun _ _ => jx_symmetric _ _
  have hM : 0 ≤ 9*(β*J/2)+6 := by linarith only [hm.positive]
  exact ⟨bound_single h hc hj hm hd.positive hv hd.one d hM hl hD
    (torque_symmetric (ferro_symm _ _ _) hx) (bounds_x hn h _ _ _)
    (fun _ ha => hd.capped_x ha),
    bound_single h hc hj hm hd.positive hv hd.one d hM hl hD
    (torque_symmetric (ferro_symm _ _ _) (GraphCost.conjugate_symmetric _)) (bounds_y hn h _ _ _)
    (fun _ ha => hd.capped_y ha)⟩

theorem initial_transfer {n : ℕ} {P : Mat (n+2)} (h : Regular P 0) (hg : Gap P c) (hc : 0 < c)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β) (hm : Phase (β*J/2) m) (hp : 0 < m) (t : ℝ) :
    Transfer (output (xxz 0 J Jz P) (2*m) t) (2*m) ((J-Jz)*t/2)
      (inputPrice J Jz β c * initialRate P (2*m)) := by
  let N := n+2
  let E := inputCost J Jz β c * initialRate P (2*m)
  have h₀ : 0 ≤ 2*m := by positivity
  have h₁ : 2*m ≤ 1 := by linarith only [hm.bounds.2]
  have hs := product_density N h₀ h₁
  have hx (x) := initial_bound h hg hc hz hj hβ hm hp (by omega)
    (propagator_unitary (ferro_symm J Jz P) x) (propagator_commutes (Commute.refl _) x)
  have hh : Action (xxz 0 J Jz P) (2*m) (J-Jz) (2*E) t (jx N) ∧
      Action (xxz 0 J Jz P) (2*m) (J-Jz) (2*E) t (jy N) := by
    rw [Sharp.xxz_split]
    exact spin (J:=J) (a:=J-Jz) (B:=xxz 0 J Jz (P-uniform (n+2))) hs.positive
      (ferro_symm _ _ _) (charge _ _ _) (fun x => by rw [←Sharp.xxz_split]; exact hx x) t
  rw [show inputPrice J Jz β c * initialRate P (2*m) = 4*(2*E)/|J-Jz| by
    unfold inputPrice E
    ring]
  exact ProductCost.transfer (ferro_symm _ _ _) (charge _ _ _) (reflect _ _ _)
    h₀ h₁ (sub_ne_zero.mpr hj.ne') hh.1 hh.2

end Squeezing.WeightedTorque
