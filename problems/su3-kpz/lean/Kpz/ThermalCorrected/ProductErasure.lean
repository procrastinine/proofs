import Kpz.ThermalCorrected.FieldTransfer
import Kpz.ThermalCorrected.RowErasure

/-!
# The spectral upper test in a product state

At zero physical inverse temperature the imaginary-time correction to
the transported spin vanishes. The error in the Heisenberg derivative
is controlled by the physical boundary residual. Both variance bounds
are evaluated with the full product weights.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing




open Filter Kpz.ThermalTransport.Weighted

variable {d : ℕ} [NeZero d] {η : Bond d} {q ψ : One d} {β : ℝ} {field : Option (One d)}

def RowBounds (η : Bond d) (q : One d) (β : ℝ) (field : Option (One d)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (B C : ℝ) (a w : ℕ), 0 ≤ B ∧ 4 ≤ a ∧
    ∀ᶠ r : ℕ in atTop, ∃ P : RowAverage η q B w r (r^a),
      (∀ k, StateView η q B r (r^a) k P.incoming (equilibrium η field P.X) (P.wave k) field) ∧
      (∀ j k, thermalNorm (equilibrium η field P.X) β (P.spin j k) ≤
         C*(r:ℝ)^(2/3+ε)*Real.sqrt (↑(r^a))) ∧
      ∀ k, thermalNorm (equilibrium η field P.X) β (P.retained (physicalBeta field β) k) ≤
         C*(r:ℝ)^(-1/3+ε)*Real.sqrt (↑(r^a))

theorem RowBounds.thermal (h : RowBounds η q β none) (G : GibbsLimit η β) (hc : η.Conserves q)
    (hp : 0 < G.susceptibility q) (hq : qᴴ = q) : SmallWaves η q β := by
  refine SmallWaves.of_rows G hc hp hq fun ε hε => ?_
  obtain ⟨B,C,a,w,hB,ha,hr⟩ := h ε hε
  refine ⟨B,C,a,w,hB,ha,?_⟩
  filter_upwards [hr] with r ⟨P,_,hs,ht⟩
  exact ⟨P,hs,ht⟩

theorem RowBounds.product (h : RowBounds η q 1 (some ψ)) (hc : η.Conserves q)
    (hq : qᴴ = q) : SmallWaves η q 1 (some ψ) := by
  intro ε hε
  obtain ⟨B,C,a,w,hB,ha,hr⟩ := h ε hε
  let Z := max C (max 1 (B+8*‖q‖))
  have hb : B+8*‖q‖ ≤ Z := (le_max_right ..).trans (le_max_right ..)
  have hz : 1 ≤ Z := (le_max_left ..).trans (le_max_right ..)
  have hz' : 0 < Z := lt_of_lt_of_le zero_lt_one hz
  have hC : C ≤ 3*Z := (le_max_left _ _ : C ≤ Z).trans (by linarith)
  refine ⟨B,3*Z,a,by positivity,ha,?_⟩
  filter_upwards [hr,eventually_ge_atTop (1:ℕ)] with r ⟨P,hv,hs,ht⟩ hr₁
  intro k
  refine SmallWave.of_means (hv k) P.p P.normalized P.positive
    (fun b j => P.spin j (RowAverage.momenta k b)) (fun b j => (P.route hc hq k b j).image 0)
    ?_ ?_ ?_
  · intro b j
    refine Route.product_error (R:=P.route hc hq k b j) ?_ (P.train j) hz
      (le_self_pow₀ hr₁ (by omega)) (one_le_pow₀ hr₁)
    exact (charge_bound q (P.small j) P.size _ _).trans
      (mul_le_mul_of_nonneg_right hb (by positivity))
  · intro b j
    refine (hs j _).trans ?_
    gcongr
  · intro b
    simp only [P.route_image hc hq]
    have h₀ := ht (RowAverage.momenta k b)
    refine h₀.trans ?_
    gcongr

end Kpz.ThermalCorrected
