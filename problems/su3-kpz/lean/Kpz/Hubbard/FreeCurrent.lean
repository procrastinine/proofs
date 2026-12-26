import Kpz.Hubbard.FreeSignal

/-!
# Current correlations on free intervals

The last on-site interaction commutes with the charge to the left
of the cut. In particular the free interval has the same central
current as the chain formed from the bonds alone.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian Kpz.Yangian.Corrected
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.Hubbard


open Kpz.Singlet (evo)
open scoped InnerProductSpace

variable (U z β : ℝ)

theorem energy_star (n : ℕ) : (energy U 0 n)ᴴ = energy U 0 n := by
  rw [energy_last,conjTranspose_add,Bond.HZ_conjTranspose,conjTranspose_loc,onsite_real]

theorem free_star (n : ℕ) :
    (freeExponent U β (chemical z) n)ᴴ = freeExponent U β (chemical z) n := by
  rw [free_exponent_eq,conjTranspose_add,Bond.HZ_conjTranspose,conjTranspose_loc,last_real]

theorem free_cut {q : One 4} (hc : (hubbard U 0).Conserves q) (n : ℕ) :
    ThermalState.current (energy U 0 (edges n)) (chainQ q n) =
      place (ThermalState.middle n) (density (hubbard U 0) q) := by
  rw [chainQ,cut,free_spin_current U _ _ hc,place_apply,density_eq,hoppingCurrent_eq]

theorem bond_cut {q : One 4} (hc : (hubbard U 0).Conserves q) (n : ℕ) :
    chainJ (hubbard U 0) q n = place (ThermalState.middle n) (density (hubbard U 0) q) := by
  rw [← open_current hc,chainQ,cut,chainH,SpinMoment.current_bond hc,place_apply,density_eq]

lemma current_cov {ι : Type} [Fintype ι] [DecidableEq ι] {D H Q J : Matrix ι ι ℂ}
    (hc : Commute D H) (he : ThermalState.current H Q = J) (hj : Jᴴ = J) (u : ℝ) :
    covariance D J (evo H u J) 1 = gibbs D 1 (J * evo H u J) := by
  have hz : gibbs D 1 J = 0 := by
    rw [← he,ThermalState.current,gibbs_neg,gibbs_spinDeriv _ _ _ _ hc,neg_zero]
  rw [covariance,connected,hj,hz,zero_mul,sub_zero]

def freePair (q : One 4) (n : ℕ) (u : ℝ) :=
  let J := chainJ (hubbard U 0) q n
  covariance (freeExponent U β (chemical z) (edges n)) J (evo (energy U 0 (edges n)) u J) 1

theorem free_current_difference {q : One 4} (hq : qᴴ = q) (hc : (hubbard U 0).Conserves q)
    (t : ℝ) :
    let v := Kpz.ThermalTransport.spinCurrent (hubbard U 0) q
    Tendsto (fun n => (freePair U z β q n t).re -
      (fieldPair (hubbard U 0) β (chemical z) n v v t).re) atTop (𝓝 0) := by
  intro v
  apply (free_difference U z β (density_star (hubbard U 0) hq) t deep_middle deep_middle).congr'
  filter_upwards with n
  have hJ := (free_cut U hc n).trans (bond_cut U hc n).symm
  have hs : (chainJ (hubbard U 0) q n)ᴴ = chainJ (hubbard U 0) q n := by
    rw [bond_cut U hc,place_star,density_star _ hq]
  unfold freePair fieldPair v
  rw [inBox_current hc,current_cov (free_commutes U z β _) hJ hs,
    current_cov (H:=chainH (hubbard U 0) n) (fieldEnergy_commute _ _ (chemical_conserved U 0 z) _) (open_current hc n) hs,
    bond_cut U hc]

theorem free_current_bound {q : One 4} (hq : qᴴ = q) (hc : (hubbard U 0).Conserves q)
    (n : ℕ) (t : ℝ) :
    ‖(freePair U z β q n t).re‖ ≤ ‖(hubbard U 0).jcur2 q‖^2 := by
  have hJ := (free_cut U hc n).trans (bond_cut U hc n).symm
  have hs : (chainJ (hubbard U 0) q n)ᴴ = chainJ (hubbard U 0) q n := by
    rw [bond_cut U hc,place_star,density_star _ hq]
  have hb : ‖chainJ (hubbard U 0) q n‖ ≤ ‖(hubbard U 0).jcur2 q‖ := by
    rw [bond_cut U hc,← density_eq]
    exact norm_place ..
  unfold freePair
  rw [current_cov (free_commutes U z β _) hJ hs,Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ((norm_gibbs_le _ _ _ (free_star U z β _)).trans
    ((norm_mul_le _ _).trans ?_))
  rw [opnorm_evo (energy_star U _),sq]
  exact mul_le_mul hb hb (norm_nonneg _) (norm_nonneg _)


end Kpz.Hubbard
