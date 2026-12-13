module

public import Mbl.Localization.SharpTail
public import Mbl.Localization.Polarization

/-!
# Many-body spin memory in all finite intervals at once

On the common field event for a site, each finite interval containing
it has a conserved spin. A particle-number-preserving diagonalizing
basis measures this spin exactly. Every column is polarized at the
original site, and strictly local spin approximants are available at
every physical radius.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset MeasureTheory Mbl.Memory Mbl.Memory.Ising Mbl.Memory.ProductSystem
open scoped ENNReal Matrix.Norms.L2Operator

namespace Spin

variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → ℤ} {i : I}
    {H : Matrix I I ℝ} {U : Modes H} {q : ℝ}

/-- The total allowed operator error for a conserved sign. -/
def signError (q : ℝ) := 4 * q / (1 - q)

/-- Error of approximation at radius R in the physical tensor product. -/
def radiusError (q : ℝ) (R : ℕ) := 16 * q ^ (R + 1) / (1 - q)

/-- Locality with a geometric tail at the full spatial exponent. -/
def SpatialSign (p : I → ℤ) (i : I) (Q : Operator I) (q : ℝ) : Prop :=
  ∀ R : ℕ, ∃ Y : Operator I,
    OnSites (window (distance p i) R) (Y : Op (fun _ : I => Bool)) ∧
    Y.IsHermitian ∧ Y * Y = 1 ∧ trace Y = 0 ∧ ‖Q - Y‖ ≤ radiusError q R

/-- Uniform control at the site for the full many-body Hamiltonian.
Polarization holds in every basis implementing the specified labeling
of all mode occupations. -/
structure Protected (hp : Function.Injective p) (U : Modes H) (i : I) (q : ℝ) : Prop where
  memory : SpinMemory (exchange H) (siteZ i) (dressedSpin hp U i) (signError q)
  localSign : SpatialSign p i (dressedSpin hp U i) q
  basis : ∃ W, Diagonalizes hp U W
  readout : ∀ W, Diagonalizes hp U W → ∀ c,
    wrongSpin W i c ≤ signError q ^ 2 / 4 ∧
    1 - spin i c * (coords W (siteZ i) c c).re ≤ signError q ^ 2 / 2

theorem spatial_sign (hp : Function.Injective p) (h : GeometricAt p i U q)
    (hq : 0 ≤ q) (hq' : q < 1 / 3) :
    SpatialSign p i (dressedSpin hp U i) q := by
  intro R
  have hl := h.small hp hq hq'
  have hc := (U.assigned i hl).center hl
  have hin : i ∈ window (distance p i) R := by simp
  obtain ⟨v, hv, hs, he⟩ := (fermions hp).truncate_spin (U.row_sum (U.assignment i))
    hin (lt_trans (by norm_num) hc)
  let F := (fermions hp).single v hv
  refine ⟨charge ((fermions hp).wave v), wave_onSites hp hs, charge_selfAdjoint _,
    F.charge_sq (), F.charge_trace (), he.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (h.absolute_tail hp hq hq' R)
    (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by unfold radiusError; ring)

/-- Deterministic transfer from the full distance estimate to a
localized sign, all-time memory and polarization of each column. -/
theorem protected_of_geometric (hp : Function.Injective p) (ha : PathMatrix p H)
    (h : GeometricAt p i U q) (hq : 0 ≤ q) (hq' : q < 1 / 3) :
    Protected hp U i q := by
  have hd : ‖siteZ i - dressedSpin hp U i‖ ≤ signError q := by
    refine (dressedSpin_close hp U i (h.small hp hq hq')).trans ?_
    exact (mul_le_mul_of_nonneg_left (h.leakage hp hq (by linarith))
      (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by unfold signError; ring)
  refine ⟨spinMemory_of_close (exchange_hermitian hp ha U) (siteZ_hermitian _) (siteZ_sq _)
    (dressedSpin_hermitian hp U i) (dressedSpin_sq hp U i) (dressedSpin_trace hp U i)
    (dressedSpin_conserved hp ha U i) hd, spatial_sign hp h hq hq',
    exists_diagonalizer hp ha U, fun W hw c => ?_⟩
  have he := wrongSpin_le hw.unitary (hw.sign i) hd c
  refine ⟨he, ?_⟩
  rw [polarization_identity hw.unitary]
  linarith

end Spin

namespace Extension

open Mbl.Probability

variable {A : Matrix ℤ ℤ ℝ} {i : ℤ} {M ρ β s ε g q : ℝ} {x : ℤ → ℝ}
    {μ : Measure (ℤ → ℝ)} [IsProbabilityMeasure μ]

/-- All finite intervals containing the specified center have a
localized sign with the same error estimates. -/
def AllSpins (A : Matrix ℤ ℤ ℝ) (x : ℤ → ℝ) (i : ℤ) (q : ℝ) : Prop :=
  ∀ a b : ℤ, ∀ u : Finset.Icc a b, (u : ℤ) = i →
    ∀ U : Modes (sampled A (Finset.Icc a b) x),
      Spin.Protected (sites (Finset.Icc a b)).injective U u q

theorem Centered.all_spins (h : Centered A x i q 0) (ha : Background A g)
    (hq : 0 ≤ q) (hq' : q < 1 / 3) : AllSpins A x i q := by
  intro a b u hu U
  exact Spin.protected_of_geometric (sites _).injective
    (Spin.path_diagonal (ha.path_slice _) _) (h.geometric u hu U) hq hq'

/-- Every finite interval, every time, every column of the labeled
eigenbasis and every truncation radius share a single exceptional set. -/
theorem all_volume_spin (ha : Background A g)
    (hμ : ∀ j, ConditionalBound μ j (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1)
    (hM : 0 ≤ M) (hg : 0 < g) (hε : 0 < ε) (hw : Weak M ρ β s ε g)
    (hb : g ^ (ε * s * β / 32) < 1) (hq : g ^ (1 - ε) < 1 / 3)
    (hm : ∀ᵐ y ∂μ, ∀ j, |A j j + y j| ≤ M) (i : ℤ) :
    let b := g ^ (ε * s * β / 32)
    μ {x | ¬ AllSpins A x i (g ^ (1 - ε))} ≤ ENNReal.ofReal (2 * b / (1 - b)) := by
  have ht := centered_sharp ha hμ hρ hs hsβ hβ hM hg hε hw hb hm i 0
  dsimp only at ht
  rw [Nat.zero_add, pow_one] at ht
  refine (measure_mono ?_).trans ht
  intro y hn hc
  exact hn (Centered.all_spins hc ha (by positivity) hq)

end Extension

end Mbl.Localization
