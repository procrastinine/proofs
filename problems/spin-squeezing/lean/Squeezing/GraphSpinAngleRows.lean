module

public import Squeezing.GraphSpinAngleRowsScale

@[expose] public section

/-!
# Optimal squeezing on arbitrary signed kernels with concentrated rows
-/

noncomputable section
namespace Squeezing.GraphSpin.Angle
open ChainOperators GraphDynamics GraphCost GuardHilbert OAT CubicTime Filter
  Conjecture MixedNoise PairNoise
open scoped Topology

open GraphEnergy (Mat Upper)
open Sparse (total centered width Kernels growth sizeFactor angularFactor nuSmall nuSharp threshold)

namespace Signed

variable {n : ℕ → ℕ} {K : ∀ k, Op (n k+2)} {X Z : ∀ k, Mat (n k+2)}
    {J Jz δ C η q b β U : ℝ} {t : ℕ → ℝ}

namespace Magnet
variable (h : Magnet X Z J Jz δ C η K)
include h

theorem protocol (hp : 1-η < nuSmall) :
    ∃ c : ℝ, 0 < c ∧ Family (n:=n) (fun k => quench (system K X Z k))
      (J-Jz) (fun k => 4*(c*errorSeq X Z J Jz k)/|J-Jz|) (|J-Jz|/2) := by
  obtain ⟨p,hp',hg⟩ := h.graphs
  have he := Angle.protocol hg (sub_ne_zero.mpr h.coupling) (h.small hp)
  rw [hp',literal] at he
  exact he

theorem critical_protocol (hp : 1-η ≤ nuSharp) :
    ∃ R : ℕ → ℝ, Family (n:=n) (fun k => quench (system K X Z k))
      (J-Jz) R (|J-Jz|/2) ∧ Critical n R := by
  obtain ⟨p,hp',hg⟩ := h.graphs
  have he := Angle.critical_protocol hg (sub_ne_zero.mpr h.coupling) (h.critical_bound hp)
  rw [hp',literal] at he
  exact he

theorem sharp_protocol (hp : 1-η < nuSharp) :
    ∃ R : ℕ → ℝ, Family (n:=n) (fun k => quench (system K X Z k))
      (J-Jz) R (|J-Jz|/2) ∧ Sharp n R := by
  obtain ⟨p,hp',hg⟩ := h.graphs
  have he := Angle.sharp_protocol hg (sub_ne_zero.mpr h.coupling) (h.sharp hp)
  rw [hp',literal] at he
  exact he

theorem cubic (hp : 1-η ≤ nuSharp) (hA : ∀ k, (system K X Z k).toLinearMap.IsSymmetric) :
    cubicReadout (GraphCost.sample h.size hA) := by
  obtain ⟨p,hp',hg⟩ := h.graphs
  apply Angle.cubic hg (sub_ne_zero.mpr h.coupling) (h.critical_bound hp) (h.radial_limit hp) hA
  rw [hp',literal]

theorem scalable (hp : 1-η < nuSmall) :
    ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, squeezeWitness
        (Protection.schrodinger (system K X Z k) (scale (n k)) (plusX (n k+2))) (q k) := by
  obtain ⟨_,_,hs⟩ := protocol h hp
  obtain ⟨D,_,hd⟩ := hs.action_rate
  have ht := (small_estimate h.size hs.strength).const_mul D
  rw [mul_zero] at ht
  exact ⟨_,ht,hd.mono fun _ hk => (GraphCost.witness _ _ _).mp hk.1⟩

theorem contrast (hp : 1-η < nuSmall)
    (he : Tendsto (fun k => t k/Real.sqrt (particles (n k))) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ s ∈ Set.Icc 0 (t k),
      |magnetization (quench (system K X Z k) s)-1| < ε := by
  obtain ⟨_,_,hs⟩ := protocol h hp
  exact hs.contrast he hε

theorem critical (hp : 1-η ≤ nuSharp) {b : ℝ} (hb : 0 < b) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k in atTop, squeezeWitness
      (Protection.schrodinger (system K X Z k) (b*scale (n k)) (plusX (n k+2)))
      (D/particles (n k)^(2/3:ℝ)) := by
  obtain ⟨_,hs,hR⟩ := critical_protocol h hp
  exact hs.power hR hb

theorem critical_minimum (hp : 1-η ≤ nuSharp) (hc : 0 < U) :
    ∃ q D : ℝ, 0 < q ∧ 0 < D ∧ ∀ᶠ k in atTop,
      q ≤ particles (n k)^(2/3:ℝ)*best (quench (system K X Z k)) U ∧
      particles (n k)^(2/3:ℝ)*best (quench (system K X Z k)) U ≤ D := by
  obtain ⟨_,hs,hR⟩ := critical_protocol h hp
  simpa only [Mixed.scale_square] using hs.critical hc hR

theorem minimum (hp : 1-η < nuSharp) (hc : 0 < U) :
    Tendsto (fun k => particles (n k)^(2/3:ℝ) * best
      (quench (system K X Z k)) U) atTop (𝓝 ((3:ℝ)^(2/3:ℝ)/2)) := by
  obtain ⟨_,hs,hR⟩ := sharp_protocol h hp
  simpa only [GraphCost.value,Mixed.scale_square] using hs.minimum hc hR

theorem optimizer (hp : 1-η < nuSharp) (hc : 0 < U)
    (ht : ∀ᶠ k in atTop, t k ∈ times (n k) U)
    (hs : Tendsto (fun k => Mixed.cost (quench (system K X Z k) (t k)) /
      best (quench (system K X Z k)) U) atTop (𝓝 1)) :
    Tendsto (fun k => t k/scale (n k)) atTop (𝓝 (2*(3:ℝ)^(1/6:ℝ)/|J-Jz|)) := by
  obtain ⟨_,hb,hR⟩ := sharp_protocol h hp
  simpa only [clock_eq] using hb.minimizing hc hR ht hs

theorem law (hp : 1-η < nuSharp) (ht : Tendsto t atTop atTop)
    (he : Tendsto (fun k => t k/Real.sqrt (particles (n k))) atTop (𝓝 0)) :
    Tendsto (fun k => Mixed.cost (quench (system K X Z k) (t k)) /
      target (n k) ((J-Jz)*t k/2) 0) atTop (𝓝 1) := by
  obtain ⟨_,hs,hR⟩ := sharp_protocol h hp
  exact (hs.law hR ht he).2.1

theorem scalable_iff (hp : 1-η < nuSmall) (ht : ∀ᶠ k in atTop, t k ∈ times (n k) U) :
    (∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
      squeezeWitness (Protection.schrodinger (system K X Z k) (t k) (plusX (n k+2))) (q k)) ↔
      Tendsto t atTop atTop ∧
      Tendsto (fun k => t k/Real.sqrt (particles (n k))) atTop (𝓝 0) := by
  obtain ⟨_,_,hs⟩ := h.protocol hp
  exact hs.witness_iff ht

theorem outer_law (hp : 1-η < nuSmall) (ht : Tendsto t atTop atTop)
    (he : Tendsto (fun k => t k/Real.sqrt (particles (n k))) atTop (𝓝 0))
    (ho : Outer n t (errorSeq X Z J Jz)) :
    Tendsto (fun k => Mixed.cost (quench (system K X Z k) (t k)) /
      target (n k) ((J-Jz)*t k/2) 0) atTop (𝓝 1) := by
  obtain ⟨_,hc,hs⟩ := h.protocol hp
  exact hs.outer_law hc (Eventually.of_forall (error_nonnegative _ _ _ _)) ht he ho

theorem power_law (hβ : 0 < β) (hu : β < 1/2) (hb : 0 < b)
    (ht : Tendsto (fun k => t k/particles (n k)^β) atTop (𝓝 b))
    (hp : 1-η < Sparse.threshold (outerExponent β)) :
    Tendsto (fun k => Mixed.cost (quench (system K X Z k) (t k)) /
      target (n k) ((J-Jz)*t k/2) 0) atTop (𝓝 1) := by
  obtain ⟨p,hp',hg⟩ := h.graphs
  obtain ⟨hq,hh⟩ := outer_range hβ hu
  have he := Angle.power_law hg (sub_ne_zero.mpr h.coupling) hβ hu hb ht
    (h.angular_limit hq hh.le hp)
  rw [hp'] at he
  have hl (k) : quench (family K J (J-Jz) (residual X J) (residual Z Jz) k) =
      quench (system K X Z k) := congrFun (literal K X Z J Jz) k
  simpa only [hl] using he

end Magnet

end Signed

end Squeezing.GraphSpin.Angle
