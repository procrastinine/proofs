module

public import Squeezing.WeightedLab
public import Squeezing.ProductCostAttainment
public import Squeezing.GraphEnergyTorusMarginal

@[expose] public section

/-!
# Sharp mixed-product squeezing for a class of microscopic graphs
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
open Filter OAT CubicTime
open scoped Topology
variable {n : ℕ → ℕ} {T : ∀ i, Mat (n i+2)} {p r : ℝ}

theorem budget_linear (J Jz β c : ℝ) (P : Mat N) :
    budget J Jz β c P = (8*uniformCost J Jz β c/|J-Jz|)*rate P := by
  unfold budget
  ring

theorem graph_family (g : Diffuse T c) (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J)
    (hβ : 0 < β) (hm : Phase (β*J/2) m) (hp : 0 < m)
    (hr : GraphCost.Sharp n (fun i => rate (T i))) :
    ProductCost.Family (n:=n) (fun i => DiffuseSpin.output (xxz 0 J Jz (T i)) (2*m))
      (2*m) (J-Jz) (fun i => budget J Jz β c (T i)) := by
  have hn : Tendsto n atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [g.growing.eventually (eventually_ge_atTop (k+2))] with i hi
    exact Nat.le_of_add_le_add_right hi
  refine ⟨hn,by positivity,sub_ne_zero.mpr hj.ne',?_,?_⟩
  · filter_upwards [g.regular,g.gap] with i h hg t ht
    exact transfer h hg hc hz hj hβ hm _
  have hh := (show Tendsto _ _ _ from hr).const_mul (8*uniformCost J Jz β c/|J-Jz|)
  rw [mul_zero] at hh
  exact hh.congr fun i => by dsimp only; rw [budget_linear]; ring

theorem fixed_product (g : Diffuse T c) (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J)
    (hp : 0 < p) (hp' : p < 1) (hr : GraphCost.Sharp n (fun i => rate (T i))) :
    ProductCost.Family (n:=n) (fun i => DiffuseSpin.output (xxz 0 J Jz (T i)) p)
      p (J-Jz) (fun i => budget J Jz (inverseTemp J p) c (T i)) := by
  have hJ := hz.trans_lt hj
  have hh := graph_family g hc hz hj (inverseTemp_pos hJ hp hp')
    (inverseTemp_phase hJ hp hp') (half_pos hp) hr
  rwa [show 2*(p/2)=p by ring] at hh

theorem sharp_minimum (g : Diffuse T c) (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J)
    (hp : 0 < p) (hp' : p < 1) (hr : GraphCost.Sharp n (fun i => rate (T i))) (hC : 0 < C) :
    let ρ := fun i => DiffuseSpin.output (xxz 0 J Jz (T i)) p
    Tendsto (fun i => CubicTime.scale (n i)^2 * GraphCost.best (ρ i) C)
      atTop (𝓝 ((3:ℝ)^(2/3:ℝ)/(2*p^(10/3:ℝ)))) ∧
    ∀ᶠ i in atTop, ∃ t ∈ GraphCost.times (n i) C,
      Mixed.cost (ρ i t) = GraphCost.best (ρ i) C ∧ Witness (ρ i t) (GraphCost.best (ρ i) C) := by
  have hh := fixed_product g hc hz hj hp hp' hr
  exact ⟨by simpa only [ProductCost.minimum_value hp] using hh.minimum hC,hh.attained hC⟩

end Squeezing.WeightedTorque
