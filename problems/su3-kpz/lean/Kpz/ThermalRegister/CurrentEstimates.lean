import Kpz.ThermalRegister.CurrentSummation

/-!
# The thermal current coupled to a quadratic gate

The bound holds on the entire register space, including any
multiplicity of an irreducible representation. Along the physical
spin direction its leading coefficient is the signed bond constant
times the mean susceptibility, with a factor determined by the
gate and the variance of the auxiliary spin.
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

theorem Readout.estimates {h₀ K : ℝ} {p r : ℕ} [NeZero p] [NeZero r]
    {ξ : Bond p} {j : Obs p 2} {J : ℂ}
    (hv : 0 < V.cT) (hh : 0 < h₀) (v : Fin N → ℝ) (μ : Law) (hk : 0 ≤ K)
    (F : Readout d r ξ β j)
    (ha : ∀ Y : One d, HasSum (fun m => (μ.mark m:ℂ) * F.read (sumSpin Y) m) 0)
    (hj : HasSum (fun m => (μ.mark m:ℂ) * F.read (ordered V (V.act v)) m) J) :
    ∃ T C : ℝ, 0 < T ∧ 0 ≤ C ∧
      ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {s : ℕ}
      (P : Quadratic V α s h₀), 1 ≤ s → ∀ u : ℝ, (s:ℝ) ≤ u → (s:ℝ)/u ≤ T →
      ∀ U : Gate α p, F.detects (P.gate u) U →
      ∀ ρ : Mat α, Smooth (alphabet P) (s:ℝ)⁻¹ (ρ-1) (K*((s:ℝ)/u)^2) →
      ∀ k : ℝ, let ε := (s:ℝ)⁻¹
               let t := (s:ℝ)/u
               let f := marked ξ β μ U ρ j k
               (∀ X, ‖f X‖ ≤ C * (ε^2*t^3 + |k| * ε*t^2) * normalizedHS X) ∧
               ‖f (generator P v) - (multiplier P u:ℂ) *
                 J‖ ≤
                 C * (ε^2*t^4 + |k| * ε*t^2) * normalizedHS (generator P v) := by
  obtain ⟨D,hD,hx⟩ := expansions hv hh
  have hd : 0 ≤ D := zero_le_one.trans hD
  obtain ⟨T,hT,hb⟩ := budget_summable μ d r hd K
  let M := ∑' m, μ.mark m * budget d (r*Mark.width m) D K T
  have hm : 0 ≤ M := tsum_nonneg (fun m => mul_nonneg (μ.mark_pos m).le
    (budget_nonneg d (r*Mark.width m) hd hk T))
  refine ⟨T, ‖j‖ * M,hT, by positivity,?_⟩
  intro α _ _ _ s P hs u hu hu' U hU ρ hρ k
  have hex := hx P hs u hu
  have hε : (s:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hs)
  constructor
  · intro X
    have h := hex.average hk hρ hε hu' X hU (p := 3) (z := 0)
      (P := ordered V (V.act v)) (by
        intro n
        rw [zero_smul,sub_zero]
        exact hex.multiple_size hk hρ X n) k μ (ha _) hj hb.hasSum
    rw [zero_mul,sub_zero] at h
    exact h
  · exact hex.average hk hρ hε hu' _ hU
      (physical_error hs hex hk hρ v) k μ (ha _) hj hb.hasSum

theorem marked_estimates {h₀ K : ℝ} (hv : 0 < V.cT) (hh : 0 < h₀)
    (he : η.h = toCfg h) (hi : Invariant V h) (hy : y ≠ 0)
    (hσ : σ ≠ 0) (ht : Test V h σ (V.act y)) (v : Fin N → ℝ)
    (β : ℝ) (S : Scale (Z η β)) (hk : 0 ≤ K) :
    ∃ T C : ℝ, 0 < T ∧ 0 ≤ C ∧
      ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {s : ℕ}
      (P : Quadratic V α s h₀), 1 ≤ s → ∀ u : ℝ, (s:ℝ) ≤ u → (s:ℝ)/u ≤ T →
      ∀ ρ : Mat α, Smooth (alphabet P) (s:ℝ)⁻¹ (ρ-1) (K*((s:ℝ)/u)^2) →
      ∀ k : ℝ, let ε := (s:ℝ)⁻¹
               let t := (s:ℝ)/u
               let f := marked η β (law η β S) (P.gate u) ρ (η.jcur2 (V.act v)) k
               (∀ X, ‖f X‖ ≤ C * (ε^2*t^3 + |k| * ε*t^2) * normalizedHS X) ∧
               ‖f (generator P v) - (multiplier P u:ℂ) *
                 ((σ:ℂ) * meanSusceptibility (susceptibility η (V.act v)) β)‖ ≤
                 C * (ε^2*t^4 + |k| * ε*t^2) * normalizedHS (generator P v) := by
  have hr := reflection_of_test he hi hy hσ ht
  obtain ⟨T,C,hT,hC,hm⟩ := Readout.estimates hv hh v (law η β S) hk
    (direct η β (η.jcur2 (V.act v))) (fun Y => marked_additive he hi hr v Y β S)
    (marked_current_yangian he hi hy ht v β S)
  refine ⟨T,C,hT,hC,?_⟩
  intro α _ _ _ s P hs u hu ht
  exact hm P hs u hu ht (P.gate u) (fun Z H m => marked_full _ Z H he hi v β m)

end Kpz.ThermalRegister.Response
