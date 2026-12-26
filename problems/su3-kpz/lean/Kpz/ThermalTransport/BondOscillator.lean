import Kpz.ThermalTransport.Oscillator
import Kpz.ThermalRegister.CutImagCharge

/-!
# Energy cost of an inhomogeneous spin rotation

Conservation on each bond removes the constant part of a spatial spin
profile from both commutators in the sum rule. Only the sum of squared
differences of neighbouring coefficients remains in the estimate.
-/

noncomputable section

open Matrix Finset MeasureTheory Filter Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Singlet
open Kpz.ThermalState
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.ThermalTransport.SumRule

open Kpz.Yangian (HZ_bonds)
open Kpz.Experiment

variable {d n : ℕ} [NeZero d] {η : Bond d} {q : One d}

/-- A spin density with arbitrary complex spatial coefficients. -/
def profile (q : One d) (a : Fin (n+1) → ℂ) : Obs d (n+1) := ∑ i, a i • loc i q

omit [NeZero d] in
lemma profile_star (hq : qᴴ = q) (a : Fin (n+1) → ℂ) :
    (profile q a)ᴴ = profile q (fun i => conj (a i)) := by
  simp only [profile,conjTranspose_sum,conjTranspose_smul,conjTranspose_loc,Complex.star_def,hq]

omit [NeZero d] in
lemma profile_comm (q : One d) (a : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    Commute (profile q a) (loc i q) := by
  refine Commute.sum_left _ _ _ fun j _ => Commute.smul_left ?_ _
  by_cases h : j = i
  · rw [h]
    exact Commute.refl _
  · exact loc_comm h q q

lemma profile_bond (hc : η.Conserves q) (a : Fin (n+1) → ℂ) (j : Fin n) :
    bracket (η.bondF 0 (n+1) j.val) (profile q a) =
      (a j.castSucc - a j.succ) • bracket (η.bondF 0 (n+1) j.val) (loc j.castSucc q) := by
  have h := Auxiliary.conserved_bond hc j
  change adM _ (∑ i, a i • loc i q) = _ • adM _ _
  rw [map_sum]
  rw [sum_congr rfl fun i _ => by rw [map_smul,h.deriv i]]
  simp only [smul_sub,Finset.sum_sub_distrib,smul_ite,smul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,sub_smul]

private lemma exchange {ι : Type} [Fintype ι] {A B : Matrix ι ι ℂ}
    (h : Commute A B) (C : Matrix ι ι ℂ) :
    bracket A (bracket C B) = bracket B (bracket C A) := by
  unfold bracket
  simp only [Matrix.mul_sub,Matrix.sub_mul]
  rw [← mul_assoc A B,h.eq,mul_assoc C B A,mul_assoc C A B,h.eq]
  simp only [Matrix.mul_assoc]
  abel

def cost (η : Bond d) (q : One d) : ℝ := 4*‖η.h‖*‖q‖^2

lemma cost_nonneg (η : Bond d) (q : One d) : 0 ≤ cost η q := by unfold cost; positivity

lemma double_bond (hc : η.Conserves q) (hq : qᴴ = q) (a : Fin (n+1) → ℂ) (j : Fin n) :
    ‖bracket (profile q a)ᴴ (bracket (η.bondF 0 (n+1) j.val) (profile q a))‖ ≤
      cost η q * ‖a j.castSucc - a j.succ‖^2 := by
  have hl := norm_loc_op_le j.castSucc q
  have hb : ‖η.bondF 0 (n+1) j.val‖ ≤ ‖η.h‖ := by
    have he := Kpz.Rows.Gate.bondF_eq_padL η 0 (by omega : j.val+2 ≤ n+1)
    rw [zero_add] at he
    rw [he]
    exact norm_padL_le (by omega) 0 _
  have hs (X Y : Obs d (n+1)) (z : ℂ) : bracket X (z • Y) = z • bracket X Y := by
    simp only [bracket,Matrix.smul_mul,Matrix.mul_smul,smul_sub]
  rw [profile_star hq,profile_bond hc,hs,exchange (profile_comm _ _ _),
    profile_bond hc,hs,← map_sub,norm_smul,norm_smul,RCLike.norm_conj]
  have ht : ‖bracket (loc j.castSucc q) (bracket (η.bondF 0 (n+1) j.val) (loc j.castSucc q))‖ ≤
      cost η q := by
    unfold bracket
    refine (norm_comm_le _ _).trans ((mul_le_mul_of_nonneg_left (norm_comm_le _ _) (by positivity)).trans ?_)
    unfold cost
    calc
      _ ≤ 2*‖q‖*(2*‖η.h‖*‖q‖) := by gcongr
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
    (norm_nonneg _)).trans_eq (by ring)

lemma double_chain (hc : η.Conserves q) (hq : qᴴ = q) (a : Fin (n+1) → ℂ) :
    ‖bracket (profile q a)ᴴ (bracket (η.HZ 0 (n+1)) (profile q a))‖ ≤
      cost η q * ∑ j : Fin n, ‖a j.castSucc - a j.succ‖^2 := by
  simp only [HZ_bonds,bracket,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => double_bond hc hq a j)

end Kpz.ThermalTransport.SumRule
