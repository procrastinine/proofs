import Kpz.ThermalCorrected.PlaneView

/-!
# Removing the last field from a spin measurement

Replacing the energy at the last site by another Hermitian matrix
changes a two-spin function in the middle by an exponentially small
amount. The bound follows by using a one-dimensional register in the
estimate for a bond observable.
-/

noncomputable section
open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalTransport.FiniteRow

variable {d n r : ℕ} [NeZero d] {η : Bond d} {p q : One d} {β t : ℝ}

def lastField (p : One d) (n : ℕ) := siteHom Unit (Cfg d (n+1)) (loc (Fin.last n) p)

theorem lastField_perturbation (hp : pᴴ = p) (n : ℕ) :
    Perturbation (endSite true n) (lastField p n) ‖p‖ where
  site A ha := by
    have hc : Commute A (loc (Fin.last n) p) := comm_loc_iff _ ha p
    exact (hc.map (siteHom Unit _)).symm
  herm := by rw [lastField,conjTranspose_siteHom,conjTranspose_loc,hp]
  bound := (norm_siteHom Unit _).trans (Kpz.Experiment.norm_loc_op_le _ _)

theorem pair_lastField (η : Bond d) (p q : One d) (β t : ℝ) (i j : Fin (edges n)) :
    let H := chainH η n + loc (Fin.last (edges n)) p
    endPair η (lastField p (edges n)) β t (q ⊗ₖ (1 : One d)) i j =
      gibbs H β (loc i.castSucc q * evo H t (loc j.castSucc q)) := by
  dsimp only
  rw [endPair,free,lastField,← map_add,place_left,place_left,← evo_hom,← map_mul,gibbs_hom]
  rfl

theorem pair_lastField_bound (η : Bond d) (hp : pᴴ = p) (q : One d) (β : ℝ) (ht : 0 ≤ t) :
    ∃ (C ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧ ∀ᶠ r : ℕ in atTop, ∀ n (i j : Fin (edges n)),
      Inside n r i → Inside n r j →
      let H := chainH η n + loc (Fin.last (edges n)) p
      ‖gibbs H β (loc i.castSucc q*evo H t (loc j.castSucc q)) -
          gibbs (chainH η n) β (loc i.castSucc q*evo (chainH η n) t (loc j.castSucc q))‖ ≤ C*ρ^r := by
  obtain ⟨L⟩ := buffer_exists (one_le_correctionBound η (β/2))
  let v := 1 + 4*‖η.h‖ + 2*‖p‖
  have hv : 0 < v := by unfold v; positivity
  let ρ := max (3/4:ℝ) L.q⁻¹
  let J : Two d := q ⊗ₖ 1
  refine ⟨(3 + boundaryPrice L ‖p‖)*‖toCfg J‖^2,ρ,lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) (inv_lt_one_of_one_lt₀ L.rate),?_⟩
  filter_upwards [eventually_ge_atTop ⌈speedFor v*t⌉₊] with r hr n i j hi hj
  have hb := pair_free L (lastField_perturbation hp (edges n)) J hi hj hv
    (by unfold v; linarith [norm_nonneg p]) (by unfold v; linarith [norm_nonneg η.h]) ht
    (le_max_left _ _) (le_max_right _ _) ((Nat.le_ceil _).trans (Nat.cast_le.mpr hr))
  rw [show J = q ⊗ₖ (1:One d) from rfl,pair_lastField,place_left,place_left] at hb
  exact hb

end Kpz.ThermalTransport.FiniteRow
