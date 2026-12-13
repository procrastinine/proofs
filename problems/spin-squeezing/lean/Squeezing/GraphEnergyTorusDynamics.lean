module

public import Squeezing.GraphEnergyTorusGraphs

@[expose] public section

/-!
# Scalable squeezing for normalized power-law XXZ magnets

The initial state is the fully polarized product along the x axis,
and the evolution uses the XXZ Hamiltonian with the given periodic
couplings. The estimates hold for arbitrary choices of labelling of
the periodic sites at each volume.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Torus
open Finset

open ChainOperators GraphDynamics GraphCost GuardHilbert OAT CubicTime Filter
  Conjecture MixedNoise PairNoise
open scoped Topology

variable {d : ℕ} {n L : ℕ → ℕ} [∀ k, NeZero (L k)] {p J Jz : ℝ}
  {K : ∀ k, Op (n k+2)} {C : ℝ} {t : ℕ → ℝ}

namespace Magnet

variable (h : Magnet d p J Jz K) (e : ∀ k, Fin (n k+2) ≃ Point d (L k))
include h

theorem scalable (hp : p < 3*d/4) :
    ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, squeezeWitness (Protection.schrodinger (interaction e p J Jz K k)
        (scale (n k)) (plusX (n k+2))) (q k) := by
  obtain ⟨_,_,hs⟩ := h.protocol e hp
  obtain ⟨D,_,hd⟩ := hs.action_rate
  have ht := (small_estimate h.size hs.strength).const_mul D
  rw [mul_zero] at ht
  exact ⟨_,ht,hd.mono fun k hk => (GraphCost.witness _ _ _).mp hk.1⟩

theorem contrast (hp : p < 3*d/4)
    (he : Tendsto (fun k => t k/Real.sqrt (particles (n k))) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ s ∈ Set.Icc 0 (t k),
      |magnetization (quench (interaction e p J Jz K k) s)-1| < ε := by
  obtain ⟨_,_,hs⟩ := h.protocol e hp
  exact hs.contrast he hε

theorem critical_protocol (hp : p ≤ 7*d/12) :
    ∃ R : ℕ → ℝ, Family (n:=n) (fun k => quench (interaction e p J Jz K k))
      (J-Jz) R ∧ Critical n R := by
  have hd : (0:ℝ) < d := by exact_mod_cast h.dim
  obtain ⟨c,hc,hs⟩ := h.protocol e (by linarith)
  exact ⟨_,hs,critical_mul (Torus.critical e h.dim h.exponent hp h.axial h.easy.le) hc⟩

theorem sharp_protocol (hp : p < 7*d/12) :
    ∃ R : ℕ → ℝ, Family (n:=n) (fun k => quench (interaction e p J Jz K k))
      (J-Jz) R ∧ Sharp n R := by
  have hd : (0:ℝ) < d := by exact_mod_cast h.dim
  obtain ⟨c,_,hs⟩ := h.protocol e (by linarith)
  exact ⟨_,hs,sharp_mul (Torus.sharp e h.size h.dim h.exponent hp h.axial h.easy.le) c⟩

theorem critical (hp : p ≤ 7*d/12) {b : ℝ} (hb : 0 < b) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k in atTop,
      squeezeWitness (Protection.schrodinger (interaction e p J Jz K k)
        (b*scale (n k)) (plusX (n k+2))) (D/particles (n k)^(2/3:ℝ)) := by
  obtain ⟨_,hs,hr⟩ := h.critical_protocol e hp
  exact hs.power hr hb

theorem critical_minimum (hp : p ≤ 7*d/12) (hc : 0 < C) :
    ∃ q D : ℝ, 0 < q ∧ 0 < D ∧ ∀ᶠ k in atTop,
      q ≤ particles (n k)^(2/3:ℝ)*best (quench (interaction e p J Jz K k)) C ∧
      particles (n k)^(2/3:ℝ)*best (quench (interaction e p J Jz K k)) C ≤ D := by
  obtain ⟨_,hs,hr⟩ := h.critical_protocol e hp
  simpa only [Mixed.scale_square] using hs.critical hc hr

theorem minimum (hp : p < 7*d/12) (hc : 0 < C) :
    Tendsto (fun k => particles (n k)^(2/3:ℝ)*best
      (quench (interaction e p J Jz K k)) C) atTop (𝓝 ((3:ℝ)^(2/3:ℝ)/2)) := by
  obtain ⟨_,hs,hr⟩ := h.sharp_protocol e hp
  simpa only [GraphCost.value,Mixed.scale_square] using hs.minimum hc hr

theorem optimizer (hp : p < 7*d/12) (hc : 0 < C)
    (ht : ∀ᶠ k in atTop, t k ∈ times (n k) C)
    (hs : Tendsto (fun k => Mixed.cost (quench (interaction e p J Jz K k) (t k)) /
      best (quench (interaction e p J Jz K k)) C) atTop (𝓝 1)) :
    Tendsto (fun k => t k/scale (n k)) atTop (𝓝 (2*(3:ℝ)^(1/6:ℝ)/(J-Jz))) := by
  obtain ⟨_,hb,hr⟩ := h.sharp_protocol e hp
  simpa only [clock_eq,abs_of_pos (sub_pos.mpr h.easy)] using hb.minimizing hc hr ht hs

theorem law (hp : p < 7*d/12) (ht : Tendsto t atTop atTop)
    (he : Tendsto (fun k => t k/Real.sqrt (particles (n k))) atTop (𝓝 0)) :
    Tendsto (fun k => Mixed.cost (quench (interaction e p J Jz K k) (t k)) /
      target (n k) ((J-Jz)*t k/2) 0) atTop (𝓝 1) := by
  obtain ⟨_,hs,hr⟩ := h.sharp_protocol e hp
  exact (hs.law hr ht he).2.1

end Magnet

end Squeezing.GraphEnergy.Torus
