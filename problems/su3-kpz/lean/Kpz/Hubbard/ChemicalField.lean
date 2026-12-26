import Kpz.Hubbard.Charge
import Kpz.ThermalCorrected.FieldTransport

/-!
# A fixed chemical field for the Hubbard chain

We use a dimensionless chemical field, so the Gibbs exponent
contains the particle number with a coefficient independent of β.
The spin and every correction in the spin charge are neutral.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian Kpz.Yangian.Corrected
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.Hubbard

open Kpz.ThermalState.Block
variable (U μ z β : ℝ)

/-- The field in the exponent is z times the occupation relative to half filling. -/
def chemical : One 4 := (z:ℂ) • cast charge

lemma chemical_real : (chemical z)ᴴ = chemical z := by
  rw [chemical,conjTranspose_smul,← cast_transpose,site_conserved.2.2.2.2.2.2.2,
    Complex.star_def,Complex.conj_ofReal]

lemma chemical_spin (a : Fin 3) : Commute (chemical z) (spin a) := by
  have he : chemical z = onsite 0 (-z) := by
    simp [onsite,chemical]
  rw [he]
  exact onsite_spin _ _ _

lemma chemical_pair : loc (0 : Fin 2) (chemical z) + loc 1 (chemical z) =
    (z:ℂ) • base (left charge + right charge) := by
  rw [chemical,loc_smul,loc_smul,map_add,smul_add,← pairHom_two,pairHom_left,pairHom_right]
  rfl

theorem neutral_spin : (spinPattern U).Neutral (chemical z) where
  real := chemical_real z
  spin := chemical_spin z
  term _ i := by
    change Commute (sumSpin (chemical z) 2) (bondTerm U i)
    rw [sumSpin,Fin.sum_univ_two,chemical_pair]
    refine (Commute.smul_left ?_ _)
    refine commute_cartesian LinearMap.id (q:=fun a => (Complex.I/(U:ℂ))•base (cur (flip a))) ?_ i
    intro a
    apply Commute.smul_right
    refine sub_eq_zero.mp ?_
    rw [← map_mul,← map_mul,← map_sub]
    have h : com (left charge+right charge) (cur (flip a)) = 0 := by
      cases a
      exacts [pair_conserved.1,pair_conserved.2.1,pair_conserved.2.2.1]
    exact (congrArg base h).trans (map_zero _)

theorem chemical_conserved : (hubbard U μ).Conserves (chemical z) := by
  have hk : Commute (base kin) (loc (0:Fin 2) (chemical z) + loc 1 (chemical z)) := by
    rw [chemical_pair]
    refine Commute.smul_right (sub_eq_zero.mp ?_) _
    rw [← map_mul,← map_mul,← map_sub]
    exact (congrArg base exchange_bond.2.2).trans (map_zero _)
  have hs : Commute (onsite U μ) (chemical z) := by
    have hc : Commute (cast parity) (cast charge) := by
      rw [commute_iff_eq,← map_mul,← map_mul,show parity*charge = charge*parity by decide]
    exact ((hc.smul_left _).sub_left ((Commute.refl _).smul_left _)).smul_right _
  have h : Commute (loc (0:Fin 2) (onsite U μ)) (loc 0 (chemical z)) := by
    rw [commute_iff_eq,loc_mul_loc,loc_mul_loc,hs.eq]
  exact (hk.neg_left.add_left (h.add_right (loc_comm (by decide : (0:Fin 2) ≠ 1) _ _))).eq

theorem chemical_energy :
    (neutral_spin U z).energy (hubbard U 0) β = hubbard U (z/β) := by
  have e : bondEnergy (onsite U 0) + (-β⁻¹) • loc (0:Fin 2) (chemical z) =
      bondEnergy (onsite U (z/β)) := by
    rw [bondEnergy,bondEnergy,← Complex.coe_smul,← loc_smul,add_assoc,← loc_add]
    congr 2
    simp only [onsite,Complex.ofReal_zero,zero_smul,sub_zero,chemical,smul_smul,
      Complex.ofReal_neg,Complex.ofReal_inv,Complex.ofReal_mul,neg_mul,neg_smul,
      ← sub_eq_add_neg,div_eq_mul_inv,mul_comm (β:ℂ)⁻¹]
  unfold Pattern.Neutral.energy affineBond hubbard electronChain fieldBond
  congr 1


end Kpz.Hubbard
