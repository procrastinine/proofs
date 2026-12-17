import Kpz.ThermalRegister.CutInsertion
import Kpz.ThermalRegister.CutGrowth

/-!
# Insertion identity for the two orientations

The error on a finite interval decays faster than every exponential.
This also gives the limit when comparing any two exponentially bounded
families of test matrices.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

variable [NeZero d]

lemma free_size (η : Bond d) (n : ℕ) : ‖free η α n‖ ≤ n * ‖η.h‖ := by
  refine (norm_siteHom _ _).trans ?_
  rw [HZ_bonds]
  refine (norm_sum_le_of_le _ (fun _ _ => norm_bond η 0 _ _)).trans ?_
  simp

lemma splitFree_size (η : Bond d) (n : ℕ) :
    ‖splitFree η α n‖ ≤ (2*n+1) * ‖η.h‖ := by
  refine (norm_add_le _ _).trans ((add_le_add
    ((NonUnitalStarAlgHom.norm_apply_le _ _).trans (free_size _ _))
    ((NonUnitalStarAlgHom.norm_apply_le _ _).trans (free_size _ _))).trans ?_)
  simp only [halfEdges,Bool.false_eq_true,ite_false,ite_true,Nat.cast_add,Nat.cast_one]
  exact le_of_eq (by ring)

end Auxiliary

open Filter
open scoped Topology

namespace Train

variable [NeZero d] [Nonempty α] [Nonempty γ] {η : Bond d}
    {T : Train η R} (W : Train η S) (β : ℝ) (b : Bool)

def insertRate := Real.exp (|β| * (4*‖η.h‖+W.B))

omit [Nonempty γ] in
lemma one_le_insertRate : 1 ≤ W.insertRate β := by
  have hb := (W.local_term 0 false).nonneg
  exact Real.one_le_exp (by positivity)

lemma weight_cost (n : ℕ) :
    ‖weight (eB2 α (W.centre n)) β‖ * ‖weight (splitFree η (α × γ) n) (-β)‖ ≤
      W.insertRate β ^ (n+1) := by
  refine (mul_le_mul (norm_weight _ _) (norm_weight _ _) (norm_nonneg _)
    (Real.exp_pos _).le).trans ?_
  rw [insertRate,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,abs_neg,
    norm_eB2_eq,← mul_add,mul_left_comm (↑(n+1:ℕ)) |β|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg β)
  have hb := (W.local_term n false).nonneg
  refine (add_le_add (W.cut_size (edges n) (n+2)) (splitFree_size _ _)).trans ?_
  unfold edges
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hb,norm_nonneg η.h]

lemma FixedEnds.insertion_error (h : T.FixedEnds) {q : ℝ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ n,
      ‖Auxiliary.insertion η β (T.paired W b (edges n) (n+2)) -
        insertSide R b (n+2) (W.insertion β n) * eA2 γ (T.halfInsertion β b n)‖ ≤
        C * (1/q)^n := by
  let k := q * W.insertRate β
  let D := rapidCost η (-β) T.B W.B k
  have hc := W.one_le_insertRate β
  have hc' : 0 < W.insertRate β := by linarith
  have hk : 2 ≤ k := hq.trans (le_mul_of_one_le_right (by linarith) hc)
  have hd : 0 < D := Real.exp_pos _
  refine ⟨W.insertRate β * D,mul_pos hc' hd,fun n => ?_⟩
  have hu := left_unit (γ:=γ) (outward_unit (n:=edges n+1) R b (n+2))
  rw [← turnBy_norm_eq hu,h.insertion_difference W β b n]
  refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right
    (norm_mul_le _ _) (norm_nonneg _)).trans ?_)
  rw [turnBy_norm_eq hu,mul_right_comm]
  refine (mul_le_mul (W.weight_cost β n) (h.far_difference W β b hk n) (norm_nonneg _)
    (pow_nonneg hc'.le _)).trans ?_
  change _ * (D * (1/(q * W.insertRate β))^n) ≤ _
  rw [show 1/(q * W.insertRate β) = 1/q / W.insertRate β from (div_div _ _ _).symm,
      div_pow,pow_succ]
  have hp := (pow_pos hc' n).ne'
  exact le_of_eq (by field_simp)

lemma FixedEnds.insertion_limit (h : T.FixedEnds) :
    Tendsto (fun n => ‖Auxiliary.insertion η β (T.paired W b (edges n) (n+2)) -
      insertSide R b (n+2) (W.insertion β n) * eA2 γ (T.halfInsertion β b n)‖) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := h.insertion_error W β b le_rfl
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/2)
    (by norm_num)).const_mul C
  rw [mul_zero] at ht
  exact squeeze_zero (fun _ => norm_nonneg _) hC ht

end Train
end Kpz.ThermalTransport
