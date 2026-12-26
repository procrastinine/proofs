import Kpz.ThermalCorrected.RowComponents

/-!
# Response series of a corrected spin

The marked groups and the transfer of the connected groups of one row
satisfy all conditions of the stationary response.
-/

noncomputable section

open Finset Filter Topology Kpz.ThermalState.Block

namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian
open Matrix hiding row
open scoped Kronecker Matrix.Norms.L2Operator
open Kpz.ThermalState.Block FiniteRow.Renewal
open Kpz.Yangian.Corrected.Symmetric.Rotation hiding Bounded
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d m r s w p L : ℕ} [NeZero d] {S : Cartesian (One d)} {η : Bond d} {β u a b τ : ℝ}
  {Θ : Scale (Block.Z η β)} {γ : Type} [Fintype γ] [DecidableEq γ] {P : Pattern S γ}

/-- Bound for the delays of the marked groups with their sources. -/
def delayCost (R : Cluster.Rates (law η β Θ) m) (P : Pattern S γ) (M : Obs d 2) (L p w : ℕ) (a : ℝ) : ℝ :=
  Margin.bound R 1*groupCost P M L p w a R.q*sourceCost R P L p w +
    Margin.bound R 0*groupCost P M L p w a R.q*sourceCost R P L p w

/-- Bound for the part of the total amplitude that vanishes for a large register. -/
def restCost (R : Cluster.Rates (law η β Θ) m) (P : Pattern S γ) (M : Obs d 2) (L p w : ℕ) (a l : ℝ) : ℝ :=
  Margin.bound R 0 *
      Margin.manyCost (2*Family.joinCost L p w (P.size L)) R.q ‖M‖ +
    ((law η β Θ).c+(law η β Θ).K)*meanCost R P M L p w a l*sourceCost R P L p w

/-- Bound for the leading error of the total amplitude. -/
def fewTotal (R : Cluster.Rates (law η β Θ) m) (P : Pattern S γ) (M : Obs d 2) (L : ℕ) (a : ℝ) : ℝ :=
  Margin.bound R 0 * Margin.fewCost L (P.size L) a R.q ‖M‖

/-- Conditions on the constants of a response series, which do not depend on the
size of the register. -/
structure SeriesCost (R : Cluster.Rates (law η β Θ) m) (P : Pattern S γ) (M : Obs d 2)
    (L p w : ℕ) (a u l C D : ℝ) : Prop where
  transfer : Cluster.transferCost R (Cluster.traceCost L (P.size L) a) ≤ C
  few : fewTotal R P M L a ≤ C
  tail : Cluster.transferTail R (2*Family.joinCost L p w (P.size L)) ≤ D
  length : Cluster.bound R 1 ≤ D
  mass : Margin.bound R 0*groupCost P M L p w a R.q*sourceCost R P L p w ≤ D
  moment : delayCost R P M L p w a ≤ D
  many : restCost R P M L p w a l ≤ u*D

variable {M : Obs d 2}
variable (h : P.Passes r) (hw : ∀ c, P.width c ≤ r) (hη : Isotropic η S)
  (hu : |u| ≤ 1/2) (hR : Ready L (P.size L) τ p s) (hs : 4 ≤ s) (hp : 2 ≤ p) (hw₀ : 0 < w)
  (hr : 2*p*r ≤ w) (hL : 2*w+1 ≤ L) (hτ : |u| ≤ τ/2) (hwm : w ≤ m+1)
  (hb : Disc (budget L (P.size L)) b) (ha : 0 < a) (hab : a ≤ b/2) (hz : 0 < u) (hua : u < a)
  (R : Cluster.Rates (law η β Θ) m) (he : 16*growthRate (budget L (P.size L))*a ≤ R.c/2)
  (hj : 2*Family.joinCost L p w (P.size L)/R.q ≤ s)

/-- The transfer between the cuts in the form of the response series. -/
lemma flow_eq : flow Θ (h.steps hw hR hu w) w m =
    Cluster.transfer (law η β Θ) (Cluster.response η β (F:=fun n => P.family (n+1))
      (A:=fun n => P.inside (n+1)) (fun n => h.units hw hR (n+1)) hu w) := by
  rw [flow]
  exact congrArg _ (funext fun c => ratio_eq h hw hR hu c)

include hη hs hp hw₀ hr hL hτ hwm hb ha hab hz hua he hj

theorem pattern_series (hP : ∀ c, P.width c ≤ m+1) {l C D : ℝ}
    (hl : MarkLimits P η β M l)
    (hχ : 0 < Kpz.ThermalState.susceptibility η (S 2) β)
    (hws : w ≤ s) (hδ : (R.cutRate^2)^s ≤ 1/s) (hc : SeriesCost R P M L p w a u l C D) :
    ∃ X : Components (Cluster.pressure (law η β Θ) η (S 2) β m)
        (Cluster.squareMoment (law η β Θ) η (S 2) β m) C D u s
        (l/(6*Kpz.ThermalState.susceptibility η (S 2) β)),
      (∀ k N, X.pairing k N = wavePair Θ (h.steps hw hR hu w) S w m s M k N) ∧
      ∀ smaller : smallRatio (Cluster.pressure (law η β Θ) η (S 2) β m)
        (Cluster.squareMoment (law η β Θ) η (S 2) β m) C D u s,
      (Summable fun c => ‖flow Θ (h.steps hw hR hu w) w m c‖) ∧
      (∑' c, ‖flow Θ (h.steps hw hR hu w) w m c‖ ≤
        1 - Cluster.pressure (law η β Θ) η (S 2) β m*u^2/s^2) ∧
      Summable fun z => ‖amplitudes (amplitudes
        (markAmplitude (m:=m) Θ (h.steps hw hR hu w) w M)
        (driveLag Θ (h.steps hw hR hu w) S w m s))
        (Renewal.weight (flow Θ (h.steps hw hR hu w) w m)) z‖ := by
  have hs₁ : (1:ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
  have hs₀ : (0:ℝ) < s := by linarith
  have hq := R.pos
  have hqs : 2*(Family.joinCost L p w (P.size L)/s) ≤ R.q := by
    rw [div_le_iff₀ hq] at hj
    rw [← mul_div_assoc,div_le_iff₀ hs₀]
    linarith
  have h₁ := mark_delayed h hw hu hR hτ hwm R
    (mean_bounded (M:=M) h hw hη hu hR hs hp hw₀ hr hL hτ hwm hb ha hab hz.le hua R he hj)
  have h₂ := source_delayed h hw hu hR hs hp hw₀ hr hL hτ hwm R hws hqs
  have h₃ := h₁.product h₂
  have h₄ : Delayed (amplitudes (markAmplitude (m:=m) Θ (h.steps hw hR hu w) w M)
      (driveLag Θ (h.steps hw hR hu w) S w m s)) (delays markLag (FiniteRow.Renewal.lag w)) D D :=
    ⟨h₃.abs,h₃.length,h₃.mass.trans hc.mass,h₃.moment.trans hc.moment⟩
  have h₅ := amplitude_total h hw hη hu hR hs hp hw₀ hr hL hτ hwm hb ha hab hz.le hua R he hj hP hl
    hχ hws hδ hc.few hc.many
  let X := Cluster.components (β:=β) (F:=fun n => P.family (n+1)) (A:=fun n => P.inside (n+1))
    hη (fun n => P.realSpins n) (fun n => h.tested hw (n+1)) (fun n => P.windows (n+1) L)
    (fun n => h.units hw hR (n+1)) hu hR hs hp hw₀ hr hL hτ hwm hb ha hab hz.le hua Θ R
    (he.trans (half_le_self R.tilt.le)) hj hc.transfer hc.tail hc.length h₄ h₅
  have hX : X.q = flow Θ (h.steps hw hR hu w) w m := (flow_eq h hw hu hR).symm
  refine ⟨X,fun k N => ?_,fun hsm => ?_⟩
  · change FiniteRow.Renewal.stationary X.p X.l X.q X.m k N = _
    rw [hX]
    rfl
  · have h₆ := (X.ordinary hs₁ hsm).1
    rw [hX] at h₆
    refine ⟨h₆.abs,h₆.mass,?_⟩
    have hθ : 0 < Cluster.pressure (law η β Θ) η (S 2) β m := Cell.theta_pos _ m hχ
    exact (h₄.product (h₆.aggregate hs₁ (by positivity)).1).abs

end Kpz.ThermalTransport.FiniteRow.SpinMoment
