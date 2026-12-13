module

public import Squeezing.GraphSpinAngleFamily
public import Squeezing.GraphSpinSparseSequence
public import Squeezing.GraphEnergyTorusGraphs

@[expose] public section

/-!
# Sharp squeezing laws for power-law interactions on tori
-/

noncomputable section
namespace Squeezing.GraphSpin.Angle
open ChainOperators GraphDynamics GraphCost GuardHilbert OAT CubicTime Filter
  Conjecture MixedNoise PairNoise
open scoped Topology

open GraphEnergy.Torus (Point Magnet bonds interaction literal)
open Sparse (angular nuSharp nuSmall)
namespace Torus

variable {d : ℕ} {n L : ℕ → ℕ} [∀ k, NeZero (L k)] {p J Jz C : ℝ}
    {K : ∀ k, Op (n k+2)} {t : ℕ → ℝ}

variable (h : Magnet d p J Jz K) (e : ∀ k, Fin (n k+2) ≃ Point d (L k))
include h

theorem protocol (hp : p < nuSmall*d) :
    ∃ c : ℝ, 0 < c ∧ Family (n:=n) (fun k => quench (interaction e p J Jz K k))
      (J-Jz) (fun k => 4*(c*angular e p J Jz k)/|J-Jz|) (|J-Jz|/2) := by
  obtain ⟨b,hb,hg⟩ := h.graphs e
  have hs := Sparse.angular_small e h.size h.dim h.exponent hp h.axial h.easy.le
  have he := Angle.protocol hg (sub_pos.mpr h.easy).ne' hs
  rw [hb,literal] at he
  exact he

theorem critical_protocol (hp : p ≤ nuSharp*d) :
    ∃ R : ℕ → ℝ, Family (n:=n) (fun k => quench (interaction e p J Jz K k))
      (J-Jz) R (|J-Jz|/2) ∧ Critical n R := by
  obtain ⟨b,hb,hg⟩ := h.graphs e
  have hs := Sparse.angular_critical e h.dim h.exponent hp h.axial h.easy.le
  have he := Angle.critical_protocol hg (sub_pos.mpr h.easy).ne' hs
  rw [hb,literal] at he
  exact he

theorem sharp_protocol (hp : p < nuSharp*d) :
    ∃ R : ℕ → ℝ, Family (n:=n) (fun k => quench (interaction e p J Jz K k))
      (J-Jz) R (|J-Jz|/2) ∧ Sharp n R := by
  obtain ⟨b,hb,hg⟩ := h.graphs e
  have hs := Sparse.angular_sharp e h.size h.dim h.exponent hp h.axial h.easy.le
  have he := Angle.sharp_protocol hg (sub_pos.mpr h.easy).ne' hs
  rw [hb,literal] at he
  exact he

theorem scalable (hp : p < nuSmall*d) :
    ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, squeezeWitness
        (Protection.schrodinger (interaction e p J Jz K k) (scale (n k)) (plusX (n k+2))) (q k) := by
  obtain ⟨_,_,hs⟩ := protocol h e hp
  obtain ⟨D,_,hd⟩ := hs.action_rate
  have ht := (small_estimate h.size hs.strength).const_mul D
  rw [mul_zero] at ht
  exact ⟨_,ht,hd.mono fun _ hk => (GraphCost.witness _ _ _).mp hk.1⟩

theorem contrast (hp : p < nuSmall*d)
    (he : Tendsto (fun k => t k/Real.sqrt (particles (n k))) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ s ∈ Set.Icc 0 (t k),
      |magnetization (quench (interaction e p J Jz K k) s)-1| < ε := by
  obtain ⟨_,_,hs⟩ := protocol h e hp
  exact hs.contrast he hε

theorem critical (hp : p ≤ nuSharp*d) {b : ℝ} (hb : 0 < b) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k in atTop, squeezeWitness
      (Protection.schrodinger (interaction e p J Jz K k) (b*scale (n k)) (plusX (n k+2)))
      (D/particles (n k)^(2/3:ℝ)) := by
  obtain ⟨_,hs,hR⟩ := critical_protocol h e hp
  exact hs.power hR hb

theorem critical_minimum (hp : p ≤ nuSharp*d) (hc : 0 < C) :
    ∃ q D : ℝ, 0 < q ∧ 0 < D ∧ ∀ᶠ k in atTop,
      q ≤ particles (n k)^(2/3:ℝ)*best (quench (interaction e p J Jz K k)) C ∧
      particles (n k)^(2/3:ℝ)*best (quench (interaction e p J Jz K k)) C ≤ D := by
  obtain ⟨_,hs,hR⟩ := critical_protocol h e hp
  simpa only [Mixed.scale_square] using hs.critical hc hR

theorem minimum (hp : p < nuSharp*d) (hc : 0 < C) :
    Tendsto (fun k => particles (n k)^(2/3:ℝ) * best
      (quench (interaction e p J Jz K k)) C) atTop (𝓝 ((3:ℝ)^(2/3:ℝ)/2)) := by
  obtain ⟨_,hs,hR⟩ := sharp_protocol h e hp
  simpa only [GraphCost.value,Mixed.scale_square] using hs.minimum hc hR

theorem optimizer (hp : p < nuSharp*d) (hc : 0 < C)
    (ht : ∀ᶠ k in atTop, t k ∈ times (n k) C)
    (hs : Tendsto (fun k => Mixed.cost (quench (interaction e p J Jz K k) (t k)) /
      best (quench (interaction e p J Jz K k)) C) atTop (𝓝 1)) :
    Tendsto (fun k => t k/scale (n k)) atTop (𝓝 (2*(3:ℝ)^(1/6:ℝ)/(J-Jz))) := by
  obtain ⟨_,hb,hR⟩ := sharp_protocol h e hp
  simpa only [clock_eq,abs_of_pos (sub_pos.mpr h.easy)] using hb.minimizing hc hR ht hs

theorem law (hp : p < nuSharp*d) (ht : Tendsto t atTop atTop)
    (he : Tendsto (fun k => t k/Real.sqrt (particles (n k))) atTop (𝓝 0)) :
    Tendsto (fun k => Mixed.cost (quench (interaction e p J Jz K k) (t k)) /
      target (n k) ((J-Jz)*t k/2) 0) atTop (𝓝 1) := by
  obtain ⟨_,hs,hR⟩ := sharp_protocol h e hp
  exact (hs.law hR ht he).2.1

end Torus

end Squeezing.GraphSpin.Angle
