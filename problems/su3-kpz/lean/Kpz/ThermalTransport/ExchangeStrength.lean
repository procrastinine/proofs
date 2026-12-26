import Kpz.ThermalTransport.Strength
import Kpz.ThermalRegister.BondAxis

/-!
# The sum rule in the original site coordinates

An exchange flow on the sites of a rational hierarchy is also a
nearest-neighbor chain. Identifying the two spin kernels on large
rings preserves the susceptibility as well as the normalized spectra.
In particular the bound is independent of how many sites are grouped
together in the construction of an infinite-volume state.
-/

noncomputable section

open Matrix Finset MeasureTheory Filter Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Singlet
open Kpz.ThermalState
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.ThermalTransport.SumRule

open Kpz.Yangian Kpz.ThermalHierarchy Kpz.Yangian.Periodic
open scoped Kronecker

variable {N d m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {v : Fin N → ℝ}

def exchangeBond : Bond d := openBond (Q.interaction_herm 2 0)

def budget (v : Fin N → ℝ) := cost (exchangeBond Q) (V.act v) + 1

lemma budget_pos (v : Fin N → ℝ) : 0 < budget Q v :=
  add_pos_of_nonneg_of_pos (cost_nonneg _ _) one_pos

theorem exchange_bound (hc : width (axis 0) + 1 ≤ m) (hv : V.act v ≠ 0) (β : ℝ) :
    Bounded (Q.physicalCharge hc v β hv).spectrum.symm |β|
      (budget Q v/(Q.physicalCharge hc v β hv).correlation.χ) := by
  let η := exchangeBond Q
  let g := GibbsLimit.canonical η β
  have he : η.h = toCfg (Q.interaction 2 0) := rfl
  have hs := invariant_conserves he (Q.interaction_invariant 2 0) v
  have hp := g.susceptibility_positive _ (V.trace_act v) hv
  have hr (t : ℝ) (x : ℤ) : ∀ᶠ L in atTop,
      ringAt (Q.interaction 2 0) (V.act v ⊗ₖ 1) (V.act v ⊗ₖ 1) β t x L =
        Q.siteRing (axis 0) (V.act v) (V.act v) β t x L := by
    filter_upwards [eventually_ge_atTop 4] with L hL
    simpa only [div_self (by norm_num : (2:ℝ) ≠ 0),one_smul] using
      Q.ring_interaction_pair 2 0 (V.act v) β t x hL
  have hχ : (g.charge _ hs hp).correlation.χ = (Q.physicalCharge hc v β hv).correlation.χ := by
    unfold Correlation.χ Charge.correlation
    simp only [Q.pair_eq_of_ring hc he (Q.interaction_herm 2 0) g hv hs hp hr]
  rw [← Q.spectrum_eq_of_ring hc he (Q.interaction_herm 2 0) g hv hs hp hr,
    ← hχ,GibbsLimit.charge_susceptibility]
  intro k
  exact (current_bound g hs (V.act_herm v) hp k).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hp.le)

end Kpz.ThermalTransport.SumRule
