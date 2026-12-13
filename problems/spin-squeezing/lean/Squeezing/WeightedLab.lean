module

public import Squeezing.WeightedGraph
public import Squeezing.DiffuseXXZ

@[expose] public section

/-!
# The microscopic torque and spin action at every time after the quench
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

def uniformCost (J Jz β c : ℝ) := prefactor J Jz β c (9*(β*J/2))

theorem uniformCost_pos (hj : Jz < J) (hu : 0 < β*J/2) (hc : 0 < c) :
    0 < uniformCost J Jz β c :=
  prefactor_pos hj hu hc (by positivity)

theorem quench (h : Regular P 0) (hg : Gap P c) (hc : 0 < c)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β) (hm : Phase (β*J/2) m) (hn : 0 < N)
    (t : ℝ) :
    let B := xxz 0 J Jz (P-uniform N)
    let ρ := DiffuseSpin.output (xxz 0 J Jz P) (2*m) t
    rms ρ (torque B (jx N)) ≤ uniformCost J Jz β c * rate P ∧
    rms ρ (torque B (jy N)) ≤ uniformCost J Jz β c * rate P := by
  obtain ⟨L,d,_,he⟩ := Sharp.log_product_orbit h hz hj hβ hm t
  exact graph_bound h hg hc hz hj hβ hm hn d (mul_nonneg (by norm_num) hm.positive.le) he

theorem charge (P : Mat N) (J Jz : ℝ) :
    Commute (xxz 0 J Jz P) (jz N) := by
  rw [ferro_system]
  exact system_charge (iso_rot _ _) _

theorem reflect (P : Mat N) (J Jz : ℝ) (v : Space N) :
    Parity.allX N (xxz 0 J Jz P v) = xxz 0 J Jz P (Parity.allX N v) := by
  rw [ferro_system]
  exact system_reflection (iso_rot _ _) _ _

theorem lab (h : Regular P 0) (hg : Gap P c) (hc : 0 < c)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β) (hm : Phase (β*J/2) m) (hn : 0 < N)
    (t : ℝ) :
    let H := xxz 0 J Jz P
    let E := 2*(uniformCost J Jz β c * rate P)
    Action H (2*m) (J-Jz) E t (jx N) ∧ Action H (2*m) (J-Jz) E t (jy N) := by
  have hx (x) := quench h hg hc hz hj hβ hm hn x
  have hp := product_density N (p:=2*m) (by linarith only [hm.bounds.1]) (by linarith only [hm.bounds.2])
  dsimp only
  rw [Sharp.xxz_split]
  exact spin (J:=J) (a:=J-Jz) (B:=xxz 0 J Jz (P-uniform N)) hp.positive
    (ferro_symm _ _ _) (charge _ _ _) (fun x => by rw [←Sharp.xxz_split]; exact hx x) t

def budget (J Jz β c : ℝ) (P : Mat N) :=
  4*(2*(uniformCost J Jz β c * rate P))/|J-Jz|

theorem transfer {n : ℕ} {P : Mat (n+2)} (h : Regular P 0) (hg : Gap P c) (hc : 0 < c)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β) (hm : Phase (β*J/2) m)
    (t : ℝ) :
    Transfer (output (xxz 0 J Jz P) (2*m) t) (2*m) ((J-Jz)*t/2) (budget J Jz β c P) := by
  obtain ⟨hx,hy⟩ := lab h hg hc hz hj hβ hm (by omega) t
  exact ProductCost.transfer (ferro_symm _ _ _) (charge _ _ _) (reflect _ _ _)
    (by linarith only [hm.bounds.1]) (by linarith only [hm.bounds.2]) (sub_ne_zero.mpr hj.ne') hx hy

end Squeezing.WeightedTorque
