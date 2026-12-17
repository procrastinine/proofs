import Kpz.ModeExclusion.PulseOrthogonal
import Kpz.Profile.ScatterGapContraction

/-!
# A fourth moment bound for matrix-valued martingale differences

Write S for the sum. The diagonal terms of S†S cost at most m K².
The mixed terms with earlier index on the left are orthogonal after
grouping by their last site, and cost at most m K² as well. Taking
adjoints gives the same bound for the remaining terms.
-/
noncomputable section

open Matrix Finset Filter Topology Kpz.Rows Kpz.Setting Kpz.Lax Kpz.ThermalState
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Cut
open scoped Matrix.Norms.L2Operator InnerProductSpace
namespace Kpz.ModeExclusion.Quantum
variable {d L m : ℕ} [NeZero d] {x y z : Hs d} {K : ℝ}

open Kpz.CurrentBound Microscopic Kpz.Fibre
variable {b j : ℤ} {i k : ℕ} {X Y Z : Obs d L}


open Real
variable {F : ℕ → Obs d L}

lemma emb_adjoint_norm (b : ℤ) (X : Obs d L) : ‖emb b L Xᴴ‖ = ‖emb b L X‖ := by
  apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  rw [@norm_sq_eq_re_inner ℂ,@norm_sq_eq_re_inner ℂ,inner_emb,inner_emb,conjTranspose_conjTranspose,
    Matrix.trace_mul_comm X]

lemma emb_op (b : ℤ) (X : Obs d L) : ‖emb b L X‖ ≤ ‖X‖ := by
  rw [norm_emb,←normalizedHS_eq_nrmA]
  exact normalizedHS_op_le _

lemma emb_right (b : ℤ) (X Y : Obs d L) :
    ‖emb b L (X*Y)‖ ≤ ‖emb b L X‖*‖Y‖ := by
  rw [norm_emb,norm_emb]
  exact Experiment.nrmA_mul_right_le _ _

lemma prefix_norm (h : ∀ i < m, Last i (emb b L (F i)))
    (hc : 0 ≤ K) (hK : ∀ i < m, ‖F i‖ ≤ K) (hi : i ≤ m) :
    ‖emb b L (∑ u ∈ range i, F u)‖ ≤ √m*K := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),emb_sum,norm_sum_sq_orth]
  · refine (sum_le_sum fun u hu => pow_le_pow_left₀ (norm_nonneg _)
      ((emb_op _ _).trans (hK u ((mem_range.mp hu).trans_le hi))) 2).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (sq_nonneg _)
  intro u hu v hv hne
  exact (h u ((mem_range.mp hu).trans_le hi)).orthogonal
    (h v ((mem_range.mp hv).trans_le hi)) (by omega)

lemma mixed_norm (hb : b ≤ 0) (hm : (m:ℤ) ≤ b+L)
    (h : ∀ i < m, Last i (emb b L (F i))) (hc : 0 ≤ K) (hK : ∀ i < m, ‖F i‖ ≤ K) :
    ‖emb b L (∑ i ∈ range m, beforeTerm F i)‖ ≤ m*K^2 := by
  have ht (i : ℕ) (hi : i < m) : ‖emb b L (beforeTerm F i)‖ ≤ √m*K^2 := by
    rw [beforeTerm]
    refine (emb_right _ _ _).trans ?_
    rw [emb_adjoint_norm,sq,←mul_assoc]
    exact mul_le_mul (prefix_norm h hc hK hi.le) (hK i hi) (norm_nonneg _) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [emb_sum,norm_sum_sq_orth]
  · refine (sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (ht i (mem_range.mp hi)) 2).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul,mul_pow,sq_sqrt (by positivity)]
    ring
  exact fun i hi j hj => before_orthogonal hb hm h (mem_range.mp hi) (mem_range.mp hj)

omit [NeZero d] in
lemma square_sum (F : ℕ → Obs d L) (m : ℕ) :
    (∑ i ∈ range m, F i)ᴴ * (∑ i ∈ range m, F i) =
      (∑ i ∈ range m, (F i)ᴴ * F i) + (∑ i ∈ range m, beforeTerm F i)
        + (∑ i ∈ range m, beforeTerm F i)ᴴ := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [sum_range_succ,conjTranspose_add,Matrix.add_mul,Matrix.mul_add,ih]
    simp only [beforeTerm,conjTranspose_mul,conjTranspose_conjTranspose]
    abel

theorem fourth_bound (hb : b ≤ 0) (hm : (m:ℤ) ≤ b+L)
    (h : ∀ i < m, Last i (emb b L (F i))) (hc : 0 ≤ K) (hK : ∀ i < m, ‖F i‖ ≤ K) :
    let A := ∑ i ∈ range m, F i
    ‖emb b L (Aᴴ*A)‖ ≤ 3*m*K^2 := by
  have hd : ‖emb b L (∑ i ∈ range m, (F i)ᴴ * F i)‖ ≤ m*K^2 := by
    refine (emb_op _ _).trans ((norm_sum_le _ _).trans ?_)
    refine (sum_le_sum fun i hi => (norm_mul_le _ _).trans (show _ ≤ K^2 by
      rw [Matrix.l2_opNorm_conjTranspose,←sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hK _ (mem_range.mp hi)) _)).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul]
  have hu := mixed_norm hb hm h hc hK
  dsimp only
  rw [square_sum,emb_add,emb_add]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [emb_adjoint_norm]
  exact (add_le_add (add_le_add hd hu) hu).trans_eq (by ring)

end Kpz.ModeExclusion.Quantum

