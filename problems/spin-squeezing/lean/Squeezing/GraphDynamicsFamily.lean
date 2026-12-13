module

public import Squeezing.GraphDynamicsComparison
public import Squeezing.GraphCostBridge

@[expose] public section

/-!
# Microscopic graph conditions imply squeezing at cube-root times
-/

noncomputable section
namespace Squeezing.GraphDynamics
open ChainOperators GraphSpin GuardHilbert HybridCasimir
open scoped InnerProductSpace

variable {N l k : ℕ}

open GraphEnergy GraphCost Conjecture CubicTime OAT Filter
open scoped Topology

variable {p : Parameters} {a : ℝ} {n : ℕ → ℕ} {K : ∀ k, Op (n k + 2)}
    {x z : ∀ k, Mat (n k + 2)} {R : ℕ → ℝ}

def budget (x z : ∀ k, Mat (n k + 2)) : ℕ → ℝ :=
  fun k => cost (x k) (x k) (z k)

def family (K : ∀ k, Op (n k + 2)) (J a : ℝ) (x z : ∀ k, Mat (n k + 2)) :
    ∀ k, Op (n k + 2) := fun k => model (K k) J a (x k) (z k)

structure Graphs (p : Parameters) (K : ∀ k, Op (n k+2)) (x z : ∀ k, Mat (n k + 2)) : Prop where
  size : Tendsto n atTop atTop
  bonds : ∀ᶠ k in atTop, Admissible p (K k) (x k) (z k)

theorem small_mul (h : Small n R) (c : ℝ) : Small n (fun k => c*R k) := by
  unfold GraphCost.Small at *
  simpa only [mul_zero,mul_div_assoc] using h.const_mul c

theorem sharp_mul (h : Sharp n R) (c : ℝ) : Sharp n (fun k => c*R k) := by
  unfold Sharp at *
  simpa only [mul_zero,mul_div_assoc] using h.const_mul c

theorem critical_mul (h : Critical n R) {c : ℝ} (hc : 0 < c) :
    Critical n (fun k => c*R k) := by
  obtain ⟨D,hD,hd⟩ := h
  refine ⟨c*D,mul_pos hc hD,?_⟩
  filter_upwards [hd] with k hk
  rw [abs_mul,abs_of_pos hc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hk hc.le

theorem small_density (h : Small n R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, R k ≤ ε*(((n k+2:ℕ):ℝ)) := by
  unfold GraphCost.Small at h
  filter_upwards [h.eventually_lt_const hε] with k hk
  have hp : 1 ≤ particles (n k) := by unfold particles; linarith [Nat.cast_nonneg (α:=ℝ) (n k)]
  have hs : Real.sqrt (particles (n k)) ≤ particles (n k) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith,by nlinarith⟩
  apply ((div_lt_iff₀ (Real.sqrt_pos_of_pos (size_pos _))).mp hk).le.trans
  apply mul_le_mul_of_nonneg_left _ hε.le
  simpa only [Nat.cast_add,Nat.cast_ofNat,particles] using hs

theorem small_estimate (hn : Tendsto n atTop atTop) (hr : Small n R) :
    Tendsto (fun k => estimate (n k) (R k)) atTop (𝓝 0) := by
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp (scale_top hn))
  unfold GraphCost.Small at hr
  have he := ht.add (hr.pow 2)
  simpa only [estimate,Function.comp_def,div_pow,Real.sq_sqrt (size_pos _).le,
    zero_pow (by decide : 2 ≠ 0),add_zero] using he

namespace Graphs
variable (h : Graphs p K x z)
include h

theorem compare (hR : Small n (budget x z)) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ᶠ k in atTop, Comparison p (K k) (x k) (z k) q := by
  obtain ⟨ε,q,hε,hq,hu,hv⟩ := p.comparison
  have ht : Tendsto (fun k => n k+2) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_right _ 2) h.size
  refine ⟨q,hq,hu,?_⟩
  filter_upwards [ht.eventually hv,h.bonds,small_density hR hε] with k hk he hd
  exact hk (K k) (x k) (z k) he hd

theorem protocol (ha : a ≠ 0) (hR : Small n (budget x z)) :
    Family (n:=n) (fun k => quench (family K p.J a x z k)) a
      (fun k => 4*(p.coefficient*budget x z k)/|a|) := by
  obtain ⟨_,_,_,ht⟩ := h.compare hR
  apply GraphCost.protocol h.size ha (small_mul hR p.coefficient)
  · exact h.bonds.mono fun _ hk => model_symm hk.exchange.rotation _ _ _ _
  · exact h.bonds.mono fun _ hk => model_charge hk.exchange.rotation _ _ _ _
  · exact h.bonds.mono fun _ hk => hamiltonian_reflection hk.exchange.rotation _ _ _ _
  exact ht.mono fun _ hk t _ => ⟨hk.measuredX a t,hk.measuredY a t⟩

theorem scalable (ha : a ≠ 0) (hR : Small n (budget x z)) :
    ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, squeezeWitness
        (Protection.schrodinger (family K p.J a x z k) (scale (n k)) (plusX (n k+2))) (q k) := by
  have he := h.protocol ha hR
  obtain ⟨D,_,hd⟩ := he.action_rate
  have ht := (small_estimate h.size he.strength).const_mul D
  rw [mul_zero] at ht
  exact ⟨_,ht,hd.mono fun k hk => (GraphCost.witness _ _ _).mp hk.1⟩

theorem critical (ha : a ≠ 0) (hr : Critical n (budget x z)) {b : ℝ} (hb : 0 < b) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k in atTop, squeezeWitness
      (Protection.schrodinger (family K p.J a x z k) (b*scale (n k)) (plusX (n k+2)))
      (D/particles (n k)^(2/3:ℝ)) :=
  (h.protocol ha (hr.small h.size)).power ((critical_mul hr p.coefficient_pos).rescale ha) hb

theorem minimum (ha : a ≠ 0) (hr : Sharp n (budget x z)) {C : ℝ} (hc : 0 < C) :
    Tendsto (fun k => particles (n k)^(2/3:ℝ) * best
      (quench (family K p.J a x z k)) C) atTop (𝓝 ((3:ℝ)^(2/3:ℝ)/2)) := by
  have ht := (h.protocol ha (hr.critical.small h.size)).minimum hc
    ((sharp_mul hr p.coefficient).rescale a)
  simpa only [GraphCost.value,Mixed.scale_square] using ht

theorem optimizer (ha : a ≠ 0) (hr : Sharp n (budget x z)) {C : ℝ} (hc : 0 < C)
    {t : ℕ → ℝ} (ht : ∀ᶠ k in atTop, t k ∈ times (n k) C)
    (hs : Tendsto (fun k => Mixed.cost (quench (family K p.J a x z k) (t k)) /
      best (quench (family K p.J a x z k)) C) atTop (𝓝 1)) :
    Tendsto (fun k => t k/scale (n k)) atTop (𝓝 (2*(3:ℝ)^(1/6:ℝ)/|a|)) := by
  rw [←clock_eq]
  exact (h.protocol ha (hr.critical.small h.size)).minimizing hc
    ((sharp_mul hr p.coefficient).rescale a) ht hs

end Graphs

end Squeezing.GraphDynamics
