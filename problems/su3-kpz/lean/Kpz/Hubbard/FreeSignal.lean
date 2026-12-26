import Kpz.Hubbard.FieldTransport
import Kpz.ThermalCorrected.SeparateEnds

/-!
# Correlations of the free Hubbard interval

The last site has its full interaction energy in both the Hamiltonian and
the Gibbs exponent. The two end terms can be removed separately for every
fixed separation and time, even at zero inverse temperature.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian Kpz.Yangian.Corrected
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.Hubbard


open Kpz.Singlet (evo)

variable (U z β : ℝ)

theorem free_difference {J : Two 4} (hJ : Jᴴ = J) (t : ℝ)
    {i j : ∀ n, Fin (edges n)} (hi : deep i) (hj : deep j) :
    Tendsto (fun n =>
      (gibbs (freeExponent U β (chemical z) (edges n)) 1
       (place (i n) J * evo (energy U 0 (edges n)) t (place (j n) J))).re -
      (gibbs (fieldEnergy (hubbard U 0) β (chemical z) (edges n)) 1
       (place (i n) J * evo (chainH (hubbard U 0) n) t (place (j n) J))).re)
      atTop (𝓝 0) := by
  let θ := (neutral_spin U z).exponent (hubbard U 0) β
  have h₁ (n : ℕ) : chainH θ n + loc (Fin.last (edges n)) (-chemical z) =
      fieldEnergy (hubbard U 0) β (chemical z) (edges n) := by
    unfold chainH θ
    rw [Pattern.Neutral.exponent_open,loc_neg,add_neg_cancel_right]
  have h₂ (n : ℕ) : chainH (hubbard U 0) n + loc (Fin.last (edges n)) (onsite U 0) =
      energy U 0 (edges n) := (energy_last ..).symm
  have h₃ (n : ℕ) : chainH θ n + loc (Fin.last (edges n)) ((β:ℂ) • onsite U 0 - chemical z) =
      freeExponent U β (chemical z) (edges n) := (free_exponent_eq ..).symm
  have h := endSignal_difference (θ:=θ) (η:=hubbard U 0)
    (onsite_real U 0) (last_real U z β) (show (0 : One 4)ᴴ = 0 by simp)
    (show (-chemical z)ᴴ = -chemical z by rw [conjTranspose_neg,chemical_real])
    (fun n => by rw [h₃,h₂]; exact free_commutes ..)
    (fun n => by rw [h₁,loc_zero,add_zero]; exact fieldEnergy_commute _ _ (chemical_conserved U 0 z) _)
    hJ t hi hj
  simpa only [endSignal,h₁,h₂,h₃,loc_zero,add_zero] using h

def freeSpin (p q : One 4) (t : ℝ) (x : ℤ) (n : ℕ) :=
  (gibbs (freeExponent U β p (edges n)) 1
    (loc (ThermalState.middle n).castSucc q * evo (energy U 0 (edges n)) t (inBox n 0 (translate x (spinDensity q))))).re

theorem free_spin_difference {q : One 4} (hq : qᴴ = q) (t : ℝ) (x : ℤ) :
    Tendsto (fun n => freeSpin U β (chemical z) q t x n -
      polarSpin (hubbard U 0) β (chemical z) q t x n) atTop (𝓝 0) := by
  have hJ : (q ⊗ₖ (1:One 4))ᴴ = q ⊗ₖ (1:One 4) := by
    rw [conjTranspose_kronecker,hq,conjTranspose_one]
  apply (free_difference U z β hJ t deep_middle (deep_bulkSite x)).congr'
  filter_upwards [inBox_bulkSite q x] with n hn
  simp only [freeSpin,polarSpin,place_left,hn]



theorem free_number_difference (t : ℝ) (x : ℤ) :
    Tendsto (fun n => freeSpin U β (magnetic z) number t x n -
      polarSpin (hubbard U 0) β (magnetic z) number t x n) atTop (𝓝 0) := by
  apply (free_spin_difference (-U) z β ((hubbard_isotropic (-U) 0).herm 2) t x).congr'
  filter_upwards [inBox_bulkSite (spin 2) x,inBox_bulkSite number x,
    (exchange_zero U).polar_spin (β:=β) (fun _ i => exchange_chemical z i) t x] with n h₁ h₂ he
  have he' := exchange_dynamic_pair (-U) z β (ThermalState.middle n).castSucc (bulkSite x n).castSucc t
  rw [neg_neg] at he'
  rw [he,freeSpin,freeSpin,h₁,h₂,he']

end Kpz.Hubbard
