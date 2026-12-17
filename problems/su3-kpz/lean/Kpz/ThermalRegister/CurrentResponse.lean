import Kpz.ThermalRegister.CurrentWeight
import Kpz.ThermalRegister.CurrentEstimates

/-!
# A uniform response of quadratic registers

The static overlap forces a nonzero response on the band of
reciprocal squared rapidity. This is the weighted-space construction
for the quadratic gate in the finite-temperature argument.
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


open ScalarBlock

private lemma joint_bound (a b c d e f g : ℝ) :
    ∃ D : ℝ, 0 < D ∧ a ≤ D ∧ b ≤ D ∧ c ≤ D ∧ d ≤ D ∧ e ≤ D ∧ f ≤ D ∧ g ≤ D := by
  exact ((eventually_gt_atTop (0:ℝ)).and ((eventually_ge_atTop a).and
    ((eventually_ge_atTop b).and ((eventually_ge_atTop c).and
    ((eventually_ge_atTop d).and ((eventually_ge_atTop e).and
    ((eventually_ge_atTop f).and (eventually_ge_atTop g)))))))).exists

/-- The marked current has an extra power of s/u in the error along
the spin direction. -/
def MarkedControl {d₀ : ℕ} {V : Rep G (Fin d₀)} {P : Quadratic V α s h₀}
    [Nonempty α] (F : P.Register d u) (η : Bond d) (β : ℝ) (L : Law) (q : One d)
    (v : Fin N → ℝ) (ρ : Mat α) (J : ℂ) (C : ℝ) :=
  ∀ k : ℝ, let ε := (s:ℝ)⁻¹
           let t := (s:ℝ)/u
           let f := marked η β L F.R ρ (η.jcur2 q) k
           (∀ X, ‖f X‖ ≤ C * (ε^2*t^3 + |k| * ε*t^2) * normalizedHS X) ∧
           ‖f (generator P v) - (multiplier P u:ℂ) * J‖ ≤
             C * (ε^2*t^4 + |k| * ε*t^2) * normalizedHS (generator P v)

set_option maxHeartbeats 1200000 in
theorem response_exists {d₀ : ℕ} [NeZero d₀] {V : Rep G (Fin d₀)} {C χ : ℝ}
    (hN : 0 < N) (hv : 0 < V.cT) (v : Fin N → ℝ) (q q₀ : One d)
    (β : ℝ) (S : Scale (Z η β)) (hχ : 0 < χ) (hC : 0 ≤ C) (A B : ℝ) (J : ℂ) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ Λ : ℝ in atTop,
      ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {s : ℕ}
      (P : Quadratic V α s h₀), 1 ≤ s → Λ^2 ≤ s → (s:ℝ)^2 ≤ 2*N*variance P →
      Rapid V s h₀ (Λ*s) → ∀ F : P.Register d (Λ*s),
      Commute F.R.R (auxHom α _ (generator P v) + siteHom α _ q) →
      Transfer F η β q₀ v A → ∀ ρ : Mat α, F.Equilibrium η β (law η β S) ρ →
      MarkedControl F η β (law η β S) q v ρ J C →
      ∀ k : ℝ, |k| * (Λ*s)^2 ≤ 1 → ∀ b : ℂ,
      ‖marked η β (law η β S) F.R ρ (η.jcur2 q) k
        (outputSeries η β F.R (generator P v) (ph k 1)) - (χ:ℂ)*b‖ ≤ B →
      Nonempty (BlockResponse J b s Λ c D) := by
  let L := law η β S
  let l := L.c⁻¹ / χ
  have hl : 0 < l := div_pos (inv_pos.mpr L.cpos) hχ
  let M := spinCost V h₀ v
  have hM : 0 ≤ M := spinCost_nonneg hv h₀ v
  let E := (2 * ‖q‖ + M) * tailCost L
  have hE : 0 ≤ E := mul_nonneg (by positivity) (tailCost_nonneg L)
  obtain ⟨D,hD,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := joint_bound (Quadratic.cost V L)
    (L.c⁻¹ + G.Cadj/2 * varianceCost η β L q₀) (4*l*C)
    (2*l*C*M) (2*A*lengthCost L) (2*L.c*E) (B/χ)
  have ha := G.Cadj_pos
  refine ⟨l*G.Cadj/(4*N),D,by positivity,hD,?_⟩
  filter_upwards [eventually_ge_atTop 1] with Λ hΛ
  intro α _ _ _ s P hs hsize hg hr F hrot htr ρ H hm k hk b hb
  have hp : 0 < Λ := zero_lt_one.trans_le hΛ
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hs₀ : 0 < (s:ℝ) := by positivity
  have hz := (norm_ph k 1).le
  obtain ⟨R,⟨hR⟩,hread⟩ := phase_transition H hN hv hr hz
  let X : P.isotype := ⟨_,generator_mem P v⟩
  let Y : P.isotype := ⟨_,output_mem (generator_mem P v) H hN hv hr hz⟩
  let f := marked η β L F.R ρ (η.jcur2 q) k
  obtain ⟨hf,hq⟩ := hm k
  refine ⟨⟨↥(P.Space ρ),R,enlarged hR (sq_nonneg _) h₁,tested H f (l*(s:ℝ)^2*Λ^3),
    scaled H (s:ℝ)⁻¹ X,scaled H (L.c/s/(Λ*s)^2) Y,
    denominator η β L q₀ G.Cadj (Λ*s) (ph k 1),(staticWeight P l:ℂ),
    static_lower P hl.le hN hs hg,
    (denominator_sum η β L q₀ ha.le hk).2.trans h₂,?_,?_,?_,?_,?_⟩⟩
  · exact (tested_norm H (by positivity) (by positivity) hf).trans
      ((Band.local_bound hΛ hs' hk hl.le hC).trans h₃)
  · refine (tested_spin H hp hs hl.le X hq).trans (le_trans ?_
      (div_le_div_of_nonneg_right h₄ hp.le))
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((hs_le _).trans (generator_norm hv P hs v)) (by positivity))
      (by positivity)).trans (Band.local_response hΛ hs' hk hl.le hC hM)
  · refine (lifted_spin H hread X (by positivity)
      (spin_residual htr (by positivity) L hk)).trans ?_
    rw [Band.spin hp hs₀]
    exact div_le_div_of_nonneg_right h₅ hp.le
  · have hY : Y.val - F.series η β L (ph k 1) Y.val =
        inputSeries η β L F.R (generator P v) (ph k 1) :=
      output_equation (generator_mem P v) H hN hv hr hz
    refine (lifted_source H hread X Y (by positivity) (b:=E) ?_).trans
      ((Band.source hΛ hs' hsize L.cpos.le hE).trans (div_le_div_of_nonneg_right h₆ hp.le))
    rw [hY]
    exact source_estimate η β L hv P hs (Band.small hΛ hs' hk) v hrot
  · exact (tested_pair H hΛ hs hsize hχ Y hb).trans (div_le_div_of_nonneg_right h₇ hp.le)

end Kpz.ThermalRegister.Response
