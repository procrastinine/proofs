import Kpz.ThermalCorrected.LeftLimit
import Kpz.ThermalCorrected.FieldSpin

/-!
# The measured current overlap in a fixed field

The Gibbs exponent includes the field on both ends. Integration by
parts reduces the current measurement to correlations with the two
end terms. Only the left end survives in the limit.
-/

noncomputable section
namespace Kpz.ThermalTransport.FiniteRow

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian
open Kpz.Yangian.Corrected.Window SpinMoment Kpz.ThermalState.Block
open Matrix Finset Filter Topology
open scoped Kronecker Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n m r : ℕ} [NeZero d] {S : Cartesian (One d)} {η : Bond d}
  {γ : Type} [Fintype γ] [DecidableEq γ] {P : Pattern S γ} {f : Completion S} {κ : ℝ}

namespace Pattern.Neutral
variable {p : One d} (hp : P.Neutral p)

omit [Fintype γ] [DecidableEq γ] in
theorem full_exponent (η : Bond d) (β : ℝ) (n : ℕ) :
    (hp.exponent η β).HZ 0 (n+1) + loc (Fin.last n) (-p) = fieldEnergy η β p n := by
  rw [hp.exponent_open,loc_neg,add_neg_cancel_right]

theorem overlap_limit (hη : Isotropic η S) (hc : η.Conserves p) (hB : P.Boundary η f κ m)
    (hw : ∀ c, (P.tagged κ).width c ≤ r) (β : ℝ) :
    Tendsto (fun i => gibbs (fieldEnergy η β p (2*i)) 1
      (Kpz.ThermalState.current (η.HZ 0 (2*i+1)) (left (centralCut i) (S 2)) *
        P.charge (2*i+1))) atTop (𝓝 (hp.overlap f κ η β : ℂ)) := by
  have he := hB.flux hη hw
  have h₁ := first_half_limit (hp.exponent η β) 1 hp.minus (hη.herm 2)
    ((hp.exponent_isotropic hη β).basis_zero 2 1) he.first
  simp_rw [hp.full_exponent] at h₁
  have h₂ := last_half_limit η β hp.real hc (fun n i => hp.field_basis_zero hη β n i 2) he.last
  have h₃ := h₁.sub h₂
  rw [sub_zero] at h₃
  refine h₃.congr' ?_
  filter_upwards [eventually_ge_atTop m] with i hi
  have hs : (P.tagged κ).charge (2*i+1) = P.charge (2*i+1) +
      (κ:ℂ) • ∑ j : Fin (2*i+1), loc j (S 2) := by
    rw [charge,charge,P.tagged_corrected κ 0 _ le_rfl,whole_spin]
    rfl
  have ht := (η.HZ_comm_total (hη.conserves 2) 0 (2*i+1)).smul_right (κ:ℂ)
  have heq : spinDeriv (η.HZ 0 (2*i+1)) ((P.tagged κ).charge (2*i+1)) =
      spinDeriv (η.HZ 0 (2*i+1)) (P.charge (2*i+1)) := by
    rw [hs,spinDeriv,spinDeriv,Matrix.mul_add,Matrix.add_mul,ht.eq,add_sub_add_right_eq_sub]
  rw [current_moment (fieldEnergy_commute η β hc _),← heq,hB.global hη (by omega),
    Matrix.mul_sub,gibbs_sub]

def endResponse (η : Bond d) (β : ℝ) :=
  edgeResponse (hp.exponent η β) 1 (fun n => loc (0 : Fin (n+1)) (S 2)) (S 2)

omit [Fintype γ] [DecidableEq γ] in
theorem end_limit (hη : Isotropic η S) (hc : η.Conserves p) (β : ℝ) :
    Tendsto (fun i => gibbs (fieldEnergy η β p (2*i)) 1
      (loc 0 (S 2) * ∑ j : Fin (2*i+1), loc j (S 2))) atTop (𝓝 (hp.endResponse η β : ℂ)) := by
  have hw : FirstTerm (fun n => loc (0 : Fin (n+1)) (S 2)) (S 2) 0 := by
    simpa only [Complex.ofReal_one,one_smul] using FirstTerm.scaled 1 (hη.herm 2)
  have h₁ := first_half_limit (hp.exponent η β) 1 hp.minus (hη.herm 2)
    ((hp.exponent_isotropic hη β).basis_zero 2 1) hw
  simp_rw [hp.full_exponent] at h₁
  have h₂ := first_tail_limit η β hp.real hc (fun n i => hp.field_basis_zero hη β n i 2)
  have h₃ := h₁.add h₂
  rw [add_zero] at h₃
  refine h₃.congr fun i => ?_
  have he : Commute (loc 0 (S 2)) (left (centralCut i) (S 2)) := by
    refine Commute.sum_right _ _ _ fun j _ => ?_
    by_cases hj : 0 = j
    · rw [hj]; exact Commute.refl _
    exact loc_comm hj _ _
  rw [← gibbs_add,← he.eq,← Matrix.mul_add,left,sum_add_sum_compl]

omit [DecidableEq γ] in
theorem overlap_end (hη : Isotropic η S) (hf : f.first = 0) (κ : ℝ) (β : ℝ) :
    hp.overlap f κ η β = κ * hp.endResponse η β := by
  have ht : FirstSites (fun n => loc (0 : Fin (n+1)) (S 2)) 0 := by
    simpa using (FirstSites.scaled (1:ℂ) (S 2))
  have h := (edgeResponse_limit ((hp.exponent_isotropic hη β).basis_zero 2 1) ht).const_mul κ
  symm
  have hW (n : ℕ) : (P.tagged κ).firstFlux κ f n = (κ:ℂ)•loc (0 : Fin (n+1)) (S 2) := by
    rw [firstFlux,hf,loc_zero,spinDeriv,Matrix.zero_mul,Matrix.mul_zero,sub_zero,smul_zero,sub_zero]
  exact (h.congr (f₂:=fun n =>
    (edgeProbe (hp.exponent η β) 1 ((P.tagged κ).firstFlux κ f) (S 2) n).re)
    fun n => by rw [edgeProbe,edgeProbe,edgeMatrix_value,edgeMatrix_value,hW,smul_mul_assoc,
      gibbs_smul,Complex.re_ofReal_mul]).limUnder_eq.symm

end Pattern.Neutral
end Kpz.ThermalTransport.FiniteRow
