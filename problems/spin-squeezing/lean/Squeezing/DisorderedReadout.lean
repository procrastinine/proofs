module

public import Squeezing.DisorderedCrossing
public import Squeezing.QuarticThermalArity
public import Squeezing.ThermalSeparation
public import Squeezing.ProfileRate

@[expose] public section

/-!
# A polarized quench with linear thermal spin moments

The exchange energy of the signed dimers commutes with all collective
spin operators. Consequently the polarized dynamics has the same two
readout regimes as for the isolated charge potential, despite the lack
of macroscopic equilibrium order.
-/

noncomputable section
namespace Squeezing.Disordered

open ChainOperators HybridCasimir HybridGibbs Conjecture GuardHilbert QuarticThermal Axial Filter
open scoped Topology

variable {N n : ℕ} {K : Op N}

theorem tilted_order (hK : Order 2 K) : Order 4 (tilted K) :=
  (hK.mono (by norm_num : 2 ≤ 4)).add (Order.potential_order _ _)

theorem disordered_squeezing (hN : 1536^5 ≤ 4*n) :
    let H := hamiltonian n
    H.toLinearMap.IsSymmetric ∧ Commute H (jz (4*n)) ∧ Order 4 H ∧
    (∃ β ∈ Set.Icc (1/64:ℝ) 1, Matched H β) ∧ QuarticReadout.optimal H := by
  have hr := background_rotational n
  exact ⟨tilted_symmetric hr,tilted_commute hr,tilted_order (background_order n),
    matched (by omega),QuarticReadout.optimal_power hr hN⟩

/-- The coefficients and the cell size stay fixed along the whole family. -/
def family : Family where
  sites k := 4*(k+32)
  growing := tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun _ _ => by omega
  H k := hamiltonian (k+32)
  hermitian k := tilted_symmetric (background_rotational _)

theorem invariant : chargeInvariant family := fun _ => tilted_commute (background_rotational _)

theorem finite_order (k : ℕ) : Order 4 (family.H k) :=
  tilted_order (background_order _)

theorem exact (k : ℕ) :
    ∃ β ∈ Set.Icc (1/64:ℝ) 1, Matched (family.H k) β :=
  matched (Nat.le_add_left _ _)

theorem optimal : ∀ᶠ k in atTop, QuarticReadout.optimal (family.H k) :=
  (family.growing.eventually (eventually_ge_atTop (1536^5))).mono fun k hk =>
    QuarticReadout.optimal_power (background_rotational (k+32)) hk

theorem readout : cubicReadout family := by
  let d : ProfileFamily family := {
    K := fun k => background (k+32)
    F := fun k => potential (family.sites k) 1
    b := fun _ => 1
    D := fun _ => 15
    invariant := fun _ => background_rotational _
    regular := Eventually.of_forall fun _ => RegularProfile.quartic _ zero_le_one
    hamiltonian := fun _ => rfl }
  have hn : Tendsto (fun k => (family.sites k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp family.growing
  have ht : Tendsto (fun k => (family.sites k:ℝ)^(2/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).comp hn
  apply d.cubic zero_lt_one (Eventually.of_forall fun _ => le_rfl)
  simpa only [d,one_mul] using! ht.eventually (eventually_ge_atTop 15)

theorem linear_spin {β : ℝ} (hβ : β ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    gibbs (family.H k) (planar (family.sites k)) β ≤ 4*(family.sites k:ℝ)/3 ∧
    gibbs (family.H k) ((jz (family.sites k))^2) β ≤ 2*(family.sites k:ℝ)/3 := by
  obtain ⟨_,h⟩ := (statistics (k+32)).tilt (background_rotational _) (by omega)
  obtain ⟨_,_,_,hp,hq,_⟩ := h β hβ
  exact ⟨hp,hq⟩

theorem no_order {β : ℝ} (hβ : β ∈ Set.Icc (0:ℝ) 1) : ¬ ordered family β := by
  rintro ⟨⟨c,hc,h⟩,_⟩
  have hn : Tendsto (fun k => (family.sites k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp family.growing
  obtain ⟨k,hk,hl⟩ := (h.and (hn.eventually (eventually_gt_atTop (2/c)))).exists
  have hp : 0 < (family.sites k:ℝ) := lt_trans (by positivity) hl
  have hL := (div_lt_iff₀ hc).mp hl
  have hU := hk.trans (linear_spin hβ k).1
  linarith only [hU,hp,mul_lt_mul_of_pos_right hL hp]

end Squeezing.Disordered
