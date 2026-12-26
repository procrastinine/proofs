import Kpz.Hubbard.SpinResponse
import Kpz.ThermalCorrected.CompletedEdge

/-!
# Spin overlap in the free Hubbard interval

The Gibbs exponent includes the chemical field and the interaction
on every site, including the last. Both the first-site susceptibility
and the expectation of the current times the Yangian charge converge
to the same overlap.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian Kpz.Yangian.Corrected
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.Hubbard

variable (U z β : ℝ)

/-- The negative Gibbs exponent on an interval of n+1 sites.
The generator of the physical time evolution is `energy U 0 n`. -/
def freeExponent (U β : ℝ) (p : One 4) (n : ℕ) : Obs 4 (n+1) :=
  β • energy U 0 n - ∑ i : Fin (n+1), loc i p

lemma energy_last (U μ : ℝ) (n : ℕ) : energy U μ n =
    (hubbard U μ).HZ 0 (n+1) + loc (Fin.last n) (onsite U μ) := by
  rw [energy_form,bonds_form,Fin.sum_univ_castSucc,add_assoc]

lemma chemical_commutes : Commute (onsite U 0) (chemical z) := by
  have hc : Commute (cast parity) (cast charge) := by
    rw [commute_iff_eq,← map_mul,← map_mul,show parity*charge = charge*parity by decide]
  exact ((hc.smul_left _).sub_left ((Commute.refl _).smul_left _)).smul_right _

lemma free_commutes (n : ℕ) :
    Commute (freeExponent U β (chemical z) n) (energy U 0 n) := by
  have hc : Commute (energy U 0 n) (∑ i : Fin (n+1), loc i (chemical z)) := by
    rw [energy_last]
    exact ((hubbard U 0).HZ_comm_total (chemical_conserved U 0 z) 0 (n+1)).add_left
      (site_total (chemical_commutes U z) _)
  exact ((Commute.refl _).smul_left _).sub_left hc.symm

lemma last_real :
    ((β:ℂ) • onsite U 0 - chemical z)ᴴ = (β:ℂ) • onsite U 0 - chemical z := by
  rw [conjTranspose_sub,conjTranspose_smul,onsite_real,chemical_real,Complex.star_def,Complex.conj_ofReal]

theorem free_exponent_eq (n : ℕ) :
    freeExponent U β (chemical z) n =
      ((neutral_spin U z).exponent (hubbard U 0) β).HZ 0 (n+1) +
        loc (Fin.last n) ((β:ℂ) • onsite U 0 - chemical z) := by
  rw [freeExponent,energy_last,Pattern.Neutral.exponent_open,fieldEnergy,loc_sub,loc_smul,
    smul_add,Complex.coe_smul]
  abel

lemma spinResponse_first (hU : U ≠ 0) :
    spinResponse U z β = 2 * (neutral_spin U z).endResponse (hubbard U 0) β := by
  rw [spinResponse,(neutral_spin U z).overlap_end (hubbard_isotropic U 0) rfl,← mul_assoc]
  field_simp

/-- The first spin correlated with the total spin, on all interval lengths. -/
theorem free_susceptibility (hU : U ≠ 0) :
    Tendsto (fun n => 2 * gibbs (freeExponent U β (chemical z) n) 1
      (loc 0 (spin 2) * ∑ i : Fin (n+1), loc i (spin 2))) atTop (𝓝 (spinResponse U z β:ℂ)) := by
  have hs := ((neutral_spin U z).exponent_isotropic (hubbard_isotropic U 0) β).basis_zero 2 1
  rw [spinResponse_first U z β hU,Complex.ofReal_mul,Complex.ofReal_ofNat]
  simp_rw [free_exponent_eq]
  exact (completed_first (last_real U z β) (spin_real 2) hs).const_mul 2

/-- The current is the negative time derivative of the spin up to and
including the central site. -/
def spinCurrent (U : ℝ) (i : ℕ) :=
  ThermalState.current (energy U 0 (2*i)) (Yangian.left (centralCut i) (spin 2))

theorem free_overlap (hU : U ≠ 0) :
    Tendsto (fun i => (U:ℂ) * gibbs (freeExponent U β (chemical z) (2*i)) 1
      (spinCurrent U i * (spinPattern U).charge (2*i+1))) atTop (𝓝 (spinResponse U z β:ℂ)) := by
  have hs := ((neutral_spin U z).exponent_isotropic (hubbard_isotropic U 0) β).basis_zero 2 1
  have h := (completed_end_difference (last_real U z β) (spin_real 2) hs).const_mul (2:ℂ)
  rw [spinResponse_first U z β hU,Complex.ofReal_mul,Complex.ofReal_ofNat]
  refine h.congr fun i => ?_
  have he : spinDeriv (energy U 0 (2*i)) ((spinPattern U).charge (2*i+1)) =
      ((2/U:ℝ):ℂ) • (loc 0 (spin 2) - loc (Fin.last (2*i)) (spin 2)) :=
    spin_boundary U 0 hU _ (Nat.zero_le _) 2
  rw [spinCurrent,current_moment (free_commutes U z β _),he,mul_smul_comm,gibbs_smul,
    free_exponent_eq,← mul_assoc (U:ℂ),Complex.ofReal_div,Complex.ofReal_ofNat,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hU)]


end Kpz.Hubbard
