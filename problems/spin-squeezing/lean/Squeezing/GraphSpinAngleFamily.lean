module

public import Squeezing.GraphSpinAngleUniform
public import Squeezing.GraphDynamicsFamily

@[expose] public section

/-!
# Squeezing on graph sequences from the angular error
-/

noncomputable section
namespace Squeezing.GraphSpin.Angle
open ChainOperators GraphDynamics GraphCost GuardHilbert OAT CubicTime Filter
  Conjecture MixedNoise PairNoise
open scoped Topology

variable {p : Parameters} {a C : ℝ} {n : ℕ → ℕ} {K : ∀ k, Op (n k + 2)}
    {x z : ∀ k, GraphEnergy.Mat (n k + 2)} {t : ℕ → ℝ}

def errors (x z : ∀ k, GraphEnergy.Mat (n k+2)) : ℕ → ℝ := fun k => error (x k) (z k)

theorem cost_le (x z : ∀ k, GraphEnergy.Mat (n k+2)) (k : ℕ) :
    budget x z k / Real.sqrt (particles (n k)) ≤ errors x z k := by
  simpa only [budget,errors,Nat.cast_add,Nat.cast_ofNat,particles] using error_min (x k) (z k)

/-- Small angular error already implies a subextensive spin cost. -/
theorem density (hE : Small n (errors x z)) :
    Tendsto (fun k => budget x z k/particles (n k)) atTop (𝓝 0) := by
  refine squeeze_zero (fun k => div_nonneg (GraphEnergy.cost_pos _ _ _).le
    (size_pos _).le) (fun k => ?_) (show Tendsto _ _ _ from hE)
  have hh := div_le_div_of_nonneg_right (cost_le x z k)
    (Real.sqrt_nonneg (particles (n k)))
  rw [div_div,←sq,Real.sq_sqrt (size_pos _).le] at hh
  exact hh

variable (h : Graphs p K x z)
include h

theorem accuracy (hE : Small n (errors x z)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, Accuracy p a c (K k) (x k) (z k) := by
  obtain ⟨ε,c,hε,hc,hv⟩ := uniform p a
  have ht : Tendsto (fun k => n k+2) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_right _ 2) h.size
  refine ⟨c,hc,?_⟩
  filter_upwards [ht.eventually hv,h.bonds,(density hE).eventually_lt_const hε]
    with k hk he hd
  apply hk (K k) (x k) (z k) he
  rw [show ((n k+2:ℕ):ℝ) = particles (n k) by rw [particles]; push_cast; rfl]
  exact ((div_lt_iff₀ (size_pos _)).mp hd).le

theorem protocol (ha : a ≠ 0) (hE : Small n (errors x z)) :
    ∃ c : ℝ, 0 < c ∧ Family (n:=n) (fun k => quench (family K p.J a x z k)) a
      (fun k => 4*(c*errors x z k)/|a|) (|a|/2) := by
  obtain ⟨c,hc,hs⟩ := accuracy (a:=a) h hE
  refine ⟨c,hc,angular_protocol h.size ha hE ?_ ?_ ?_ ?_⟩
  · exact h.bonds.mono fun _ hk => model_symm hk.exchange.rotation _ _ _ _
  · exact h.bonds.mono fun _ hk => model_charge hk.exchange.rotation _ _ _ _
  · exact h.bonds.mono fun _ hk => hamiltonian_reflection hk.exchange.rotation _ _ _ _
  exact hs.mono fun k hk t ht =>
    ⟨angular_contrast a hc.le (cost_le x z k) (hk.xBound t ht),hk.yBound t ht⟩

theorem critical_protocol (ha : a ≠ 0) (hr : Critical n (errors x z)) :
    ∃ R : ℕ → ℝ, Family (n:=n) (fun k => quench (family K p.J a x z k)) a R (|a|/2) ∧
      Critical n R := by
  obtain ⟨c,_,hs⟩ := protocol h ha (hr.small h.size)
  exact ⟨_,hs,(hr.const_mul c).rescale ha⟩

theorem sharp_protocol (ha : a ≠ 0) (hr : Sharp n (errors x z)) :
    ∃ R : ℕ → ℝ, Family (n:=n) (fun k => quench (family K p.J a x z k)) a R (|a|/2) ∧
      Sharp n R := by
  obtain ⟨c,_,hs⟩ := protocol h ha (hr.critical.small h.size)
  exact ⟨_,hs,(hr.const_mul c).rescale a⟩

theorem scalable (ha : a ≠ 0) (hE : Small n (errors x z)) :
    ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, squeezeWitness
        (Protection.schrodinger (family K p.J a x z k) (scale (n k)) (plusX (n k+2))) (q k) := by
  obtain ⟨_,_,hs⟩ := protocol h ha hE
  obtain ⟨D,_,hd⟩ := hs.action_rate
  have ht := (small_estimate h.size hs.strength).const_mul D
  rw [mul_zero] at ht
  exact ⟨_,ht,hd.mono fun _ hk => (GraphCost.witness _ _ _).mp hk.1⟩

theorem contrast (ha : a ≠ 0) (hE : Small n (errors x z))
    (he : Tendsto (fun k => t k/Real.sqrt (particles (n k))) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ s ∈ Set.Icc 0 (t k),
      |magnetization (quench (family K p.J a x z k) s)-1| < ε := by
  obtain ⟨_,_,hs⟩ := protocol h ha hE
  exact hs.contrast he hε

theorem critical (ha : a ≠ 0) (hr : Critical n (errors x z)) {b : ℝ} (hb : 0 < b) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k in atTop, squeezeWitness
      (Protection.schrodinger (family K p.J a x z k) (b*scale (n k)) (plusX (n k+2)))
      (D/particles (n k)^(2/3:ℝ)) := by
  obtain ⟨_,hs,hR⟩ := critical_protocol h ha hr
  exact hs.power hR hb

theorem critical_minimum (ha : a ≠ 0) (hr : Critical n (errors x z)) (hc : 0 < C) :
    ∃ q D : ℝ, 0 < q ∧ 0 < D ∧ ∀ᶠ k in atTop,
      q ≤ particles (n k)^(2/3:ℝ)*best (quench (family K p.J a x z k)) C ∧
      particles (n k)^(2/3:ℝ)*best (quench (family K p.J a x z k)) C ≤ D := by
  obtain ⟨_,hs,hR⟩ := critical_protocol h ha hr
  simpa only [Mixed.scale_square] using hs.critical hc hR

theorem minimum (ha : a ≠ 0) (hr : Sharp n (errors x z)) (hc : 0 < C) :
    Tendsto (fun k => particles (n k)^(2/3:ℝ) * best
      (quench (family K p.J a x z k)) C) atTop (𝓝 ((3:ℝ)^(2/3:ℝ)/2)) := by
  obtain ⟨_,hs,hR⟩ := sharp_protocol h ha hr
  simpa only [GraphCost.value,Mixed.scale_square] using hs.minimum hc hR

theorem optimizer (ha : a ≠ 0) (hr : Sharp n (errors x z)) (hc : 0 < C)
    (ht : ∀ᶠ k in atTop, t k ∈ times (n k) C)
    (hs : Tendsto (fun k => Mixed.cost (quench (family K p.J a x z k) (t k)) /
      best (quench (family K p.J a x z k)) C) atTop (𝓝 1)) :
    Tendsto (fun k => t k/scale (n k)) atTop (𝓝 (2*(3:ℝ)^(1/6:ℝ)/|a|)) := by
  obtain ⟨_,hb,hR⟩ := sharp_protocol h ha hr
  simpa only [clock_eq] using hb.minimizing hc hR ht hs

theorem law (ha : a ≠ 0) (hr : Sharp n (errors x z)) (ht : Tendsto t atTop atTop)
    (he : Tendsto (fun k => t k/Real.sqrt (particles (n k))) atTop (𝓝 0)) :
    Tendsto (fun k => Mixed.cost (quench (family K p.J a x z k) (t k)) /
      target (n k) (a*t k/2) 0) atTop (𝓝 1) := by
  obtain ⟨_,hs,hR⟩ := sharp_protocol h ha hr
  exact (hs.law hR ht he).2.1

end Squeezing.GraphSpin.Angle
