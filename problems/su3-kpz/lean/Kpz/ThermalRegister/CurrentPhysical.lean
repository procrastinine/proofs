import Kpz.ThermalRegister.CurrentCutBasis
import Kpz.ThermalCurrent.VertexQuadraticPhysical
import Kpz.ThermalCurrent.VertexQuadraticCurrent
import Kpz.ThermalRegister.CurrentPacketScale
import Kpz.ThermalRegister.CurrentResponse
import Kpz.ThermalCurrent.VertexQuadraticMixing
import Kpz.ThermalCurrent.Applications

/-!
# The lower transport estimate for quadratic auxiliary ladders

The cut is chosen from the entire ladder before varying the
frequency. The packet and overlap are controlled for every
frequency in a common band.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable [NeZero d] {η : Bond d} {h : Two d} {σ β : ℝ} {v y : Fin N → ℝ}
open Kpz.Profile (normalizedHS normalizedHS_nonneg)
open Kpz.ThermalCurrent.Quadratic
variable {s : ℕ} {h₀ u : ℝ} {W : Obs d n} {P : Quadratic V α s h₀}
    {Q ρ : Mat α} {L : Law} {z : ℂ}


open Kpz.ThermalTransport Kpz.ThermalCurrent.ShortRoot
open scoped InnerProductSpace
open Endpoint

set_option maxHeartbeats 2400000 in
theorem physical_of_pairings {d₀ : ℕ} [NeZero d₀] {V : Rep G (Fin d₀)}
    (g : GibbsLimit η β) (T : Ladder V h₀)
    (hN : 0 < N) (hv : 0 < V.cT) (v : Fin N → ℝ) (q q₀ : One d)
    (hq : qᴴ = q) (hχ : 0 < g.susceptibility q) (J : ℂ) (S : Scale (Z η β))
    (A E : ℝ) {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hrow : ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {s : ℕ}
      (P : Quadratic V α s h₀), 1 ≤ s → ∀ u : ℝ, (s:ℝ) ≤ u → (s:ℝ)/u ≤ a →
      Rapid V s h₀ u → ∃ (F : P.Register d u) (ρ : Mat α) (X : g.PhysicalCut q),
        ThermalCurrent.Realizes F.R (generator P v) X ∧
        ThermalTransport.Fresh η β F.R ∧ CurrentSymmetry η q F.R ∧
        Commute F.R.R (auxHom α _ (generator P v) + siteHom α _ q) ∧
        F.Equilibrium η β (law η β S) ρ ∧ Forgets η β F.R ρ ∧
        Transfer F η β q₀ v A ∧ rate F.R ≤ E * ((s:ℝ)/u) ∧
        MarkedControl F η β (law η β S) q v ρ J C) :
    g.PhysicalResponses q J := by
  have hh : 0 < h₀ := by linarith [T.pos]
  obtain ⟨M,hM,hrapid⟩ := rapid_scale V hh
  obtain ⟨c,D,hc,hD,hr⟩ := response_exists (h₀:=h₀) hN hv v q q₀ β S hχ hC A
    (currentCost η q (law η β S)) J
  refine ⟨c,D,hc,hD,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop M,eventually_ge_atTop a⁻¹,
    hr,packet_exists (h₀:=h₀) hN hv E v β S hχ] with Λ hΛ hΛ' hΛ'' hres hp
  have hl : 0 < Λ := zero_lt_one.trans_le hΛ
  obtain ⟨B,hB,hpacket⟩ := hp
  let s₀ := ⌈Λ^2⌉₊+1
  have hcut (s : ℕ) (hs : s₀ ≤ s) : ∃ X : g.PhysicalCut q,
      ∀ k : ℝ, |k| * (s:ℝ)^2 ≤ (Λ^2)⁻¹ →
        (∀ᶠ W in atTop, ‖g.equilibrium.packet k W X.b‖ ≤ B * (s:ℝ)^2) ∧
        Summable (fun j => ⟪g.normalizedCurrent q,g.form.T j X.b⟫_ℂ) ∧
        Nonempty (BlockResponse J (g.equilibrium.phi (g.normalizedCurrent q) X.b k 0)
          s Λ c D) := by
    have hs' : 1 ≤ s := by unfold s₀ at hs; omega
    have hs₀ : 0 < (s:ℝ) := by positivity
    have hsize : Λ^2 ≤ (s:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hs)
    have hu : Rapid V s h₀ (Λ*s) :=
      hrapid hs' (mul_le_mul_of_nonneg_right hΛ' hs₀.le)
    have ha' : (s:ℝ)/(Λ*s) ≤ a := by
      rw [show (s:ℝ)/(Λ*s) = Λ⁻¹ by field_simp]
      exact (inv_le_comm₀ hl ha).mpr hΛ''
    let P := T.register s
    obtain ⟨F,ρ,X,hX,hf,hcur,hrot,H,hd,htr,hg',hm⟩ := hrow P hs' (Λ*s)
      (le_mul_of_one_le_left hs₀.le hΛ) ha' hu
    have hsym : ConservedRotations η F.R F.U P.T := ⟨H.conserved,F.rotate⟩
    have hb := hsym.box_zero (generator_commutator P v) β
    obtain ⟨hspin,hj⟩ := physical_pair hX hf hχ hcur hb S hd
    obtain ⟨hsum,hj'⟩ := current_estimate hχ hcur hq S
      (norm_of_upper H.bounds.nonnegative (by norm_num) H.bounds.upper)
      (prefix_cost hrot) (suffix_summable (generator_mem P v) H hN hv hu) hj
    refine ⟨X, fun k hk => ⟨Filter.Eventually.of_forall
      (hpacket P hs' hu F hg' ρ H g.equilibrium X.b hspin k),hsum,?_⟩⟩
    have hk' : |k| * (Λ*s)^2 ≤ 1 := by
      rw [← one_div,le_div_iff₀ (by positivity)] at hk
      rw [mul_pow,mul_comm (Λ^2),← mul_assoc]
      exact hk
    exact hres P hs' hsize (register_variance T s) hu F hrot htr ρ H hm k hk' _ (hj' k)
  refine ⟨B,(Λ^2)⁻¹,hB,by positivity,s₀,
    fun s => if hs : s₀ ≤ s then (hcut s hs).choose else (hcut s₀ le_rfl).choose,
    Filter.Eventually.of_forall ?_⟩
  intro k s hs hk
  simp only [dite_eq_left hs]
  exact (hcut s hs).choose_spec k hk

end Kpz.ThermalRegister.Response
