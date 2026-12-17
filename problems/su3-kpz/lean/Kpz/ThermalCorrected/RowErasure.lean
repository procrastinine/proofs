import Kpz.ThermalCorrected.RowAverage

/-!
# The static upper test for rank-one rows

A second-moment bound for the spin of each summand and for the
averaged outgoing current suffices. The sizes needed for the
commutator identity and for the imaginary-time primitive follow
from locality of the ends and the equilibrium current bound.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Kpz.ThermalCurrent Kpz.Yangian.Corrected.Window Weighted

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : One d}
    {H J : M ι} {a m : ℕ} {ε : ℝ}

namespace RowAverage

variable {w : ℕ} {D : ℝ} (P : RowAverage η q B w r N)

theorem estimates (hc : η.Conserves q) (hq : qᴴ = q)
    (hb : B+8*‖q‖ ≤ C)
    (hs : ∀ j k, thermalNorm P.incoming β (P.spin j k) ≤ C*(r:ℝ)^(2/3+ε)*Real.sqrt N)
    (hw : ∀ j k, thermalNorm (P.outgoing j) β (P.wave k) ≤ C*Real.sqrt N ∧
      ∀ t : ℝ, |t| ≤ 2^m*|β| → ‖imaginary (P.outgoing j) t (P.wave k)‖ ≤ C*N)
    (k : ℝ) (b : Bool) (j : P.I) :
    (P.route hc hq k b j).Sizes β C ε m r N where
  spin := hs j _
  charge := (charge_bound q (P.small j) P.size _ _).trans
    (mul_le_mul_of_nonneg_right hb (by positivity))
  train := P.train j
  current := by simpa only [route,P.reverse hq] using (hw j (momenta k b)).1
  strip := by simpa only [route,P.reverse hq] using (hw j (momenta k b)).2

end RowAverage

theorem SmallWaves.of_rows (G : GibbsLimit η β) (hc : η.Conserves q)
    (hp : 0 < G.susceptibility q) (hq : qᴴ = q)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (B C : ℝ) (a w : ℕ), 0 ≤ B ∧ 4 ≤ a ∧
      ∀ᶠ r : ℕ in atTop, ∃ P : RowAverage η q B w r (r^a),
        (∀ j k, thermalNorm P.incoming β (P.spin j k) ≤
           C*(r:ℝ)^(2/3+ε)*Real.sqrt (↑(r^a))) ∧
        ∀ k, thermalNorm P.incoming β (P.retained β k) ≤
           C*(r:ℝ)^(-1/3+ε)*Real.sqrt (↑(r^a))) :
    SmallWaves η q β := by
  intro ε hε
  obtain ⟨B,C,a,w,hB,ha,hr⟩ := h ε hε
  obtain ⟨D,hD,hw⟩ := local_wave G hc hp hq w a B hB
  let Z := max (max C D) (max 1 (B+8*‖q‖))
  have hc' : C ≤ Z := (le_max_left ..).trans (le_max_left ..)
  have hd' : D ≤ Z := (le_max_right ..).trans (le_max_left ..)
  have hb' : B+8*‖q‖ ≤ Z := (le_max_right ..).trans (le_max_right ..)
  have hz : 1 ≤ Z := (le_max_left ..).trans (le_max_right ..)
  have hz' := hD.trans_le hd'
  refine ⟨B,3*Z*(|β|+1),a,by positivity,ha,?_⟩
  filter_upwards [hr,hw a ha,eventually_ge_atTop (1:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (2*|β|^3*Z^2))] with r h₁ h₂ hr₀ h₃
  intro k
  obtain ⟨P,hs,ht⟩ := h₁
  refine SmallWave.of_average (P.input k) P.p P.normalized P.positive
    (P.route hc hq k) ?_ ?_ hz hr₀ ha (Nat.lt_two_pow_self (n:=a)).le hε.le
    (h₃.trans (Nat.cast_le.mpr (le_self_pow₀ hr₀ (by omega))))
  · refine P.estimates hc hq hb' ?_ ?_ k
    · intro j k
      refine (hs j k).trans ?_
      gcongr
    · intro j k
      have he := h₂ P.center P.length (P.start j) (P.finish j) (P.norm j) (P.herm j) k
      constructor
      · exact he.1.trans (mul_le_mul_of_nonneg_right hd' (Real.sqrt_nonneg _))
      · exact fun t ht => (he.2 _ ht).trans (mul_le_mul_of_nonneg_right hd' (by positivity))
  · intro b
    change thermalNorm P.incoming β
      (routeMean P.p (fun j => (P.route hc hq k b j).image β)) ≤ _
    simp only [P.route_image hc hq]
    refine (ht _).trans ?_
    gcongr

end Kpz.ThermalTransport.FiniteRow

