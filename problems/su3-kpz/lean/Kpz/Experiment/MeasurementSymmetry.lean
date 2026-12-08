import Kpz.Experiment.MeasurementVariance
import Kpz.Experiment.MeasurementTotal
import Kpz.Experiment.CountingTwistBase

/-! Reflection of the physical finite-chain charge-counting experiment. -/
noncomputable section
open Matrix Finset MeasureTheory NormedSpace
open scoped Matrix.Norms.Operator
namespace Kpz.Experiment

open Kpz.Rows.Finite Kpz.Setting
open Kpz.Lax
variable {d L : ℕ} [NeZero d]

private lemma rv_exp (X : Matrix (Cfg d L) (Cfg d L) ℂ) : rv (exp X)=exp (rv X) := by
  let F := Matrix.reindexAlgEquiv ℂ ℂ ((revC (d:=d) L).symm)
  exact NormedSpace.map_exp F F.toLinearMap.continuous_of_finiteDimensional X

lemma rv_unitary (t : ℝ) : rv (spinUnitary d L t)=spinUnitary d L t := by
  unfold spinUnitary
  rw [rv_exp]
  change exp (t • (Complex.I • (rv (HI d L)))) = _
  rw [rv_HI]

private lemma rv_rotation (X : Matrix (Cfg d L) (Cfg d L) ℂ) (u : ℝ) :
    rv (chargeRotation X u) = chargeRotation (rv X) u := by
  unfold chargeRotation
  rw [rv_exp]
  rfl

private lemma rv_trace (X : Matrix (Cfg d L) (Cfg d L) ℂ) : trace (rv X)=trace X :=
  Equiv.sum_comp (revC L) (fun k => X k k)

lemma rv_left_charge (q : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) :
    rv (leftCharge q N) = prefixCharge q (2*N) (2*N)-leftCharge q N := by
  let f := fun i : ℕ => if hi : i<2*N then loc (⟨i,hi⟩ : Fin (2*N)) q else 0
  have h (i : ℕ) (hi : i∈range N) : rv (f i)= f (N+(N-1-i)) := by
    have hi' := mem_range.mp hi
    dsimp only [f]
    rw [dif_pos (by omega),dif_pos (by omega),rv_loc]
    congr 1
    apply Fin.ext
    simp [Fin.val_rev]
    omega
  have H : rv (leftCharge q N) = ∑ i ∈ range N, f (N+i) := by
    change rv (∑ i ∈ range N, f i) = _
    rw [rv_sum,Finset.sum_congr rfl h]
    exact Finset.sum_range_reflect (fun i => f (N+i)) N
  rw [H]
  change _ = (∑ i ∈ range (2*N), f i) - ∑ i ∈ range N, f i
  rw [show range (2*N) = range (N+N) from congrArg range (two_mul N), Finset.sum_range_add]
  abel

lemma commute_total_left (q : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) :
    Commute (prefixCharge q (2*N) (2*N)) (leftCharge q N) := by
  rw [prefix_full,leftCharge,prefixCharge]
  apply Commute.sum_left
  intro i _
  apply Commute.sum_right
  intro j _
  split_ifs with hj
  · by_cases h : i=⟨j,hj⟩
    · subst i; exact Commute.refl _
    · exact loc_comm h q q
  · exact Commute.zero_right _

private lemma complement_twist {ι : Type*} [Fintype ι] [DecidableEq ι] {T A V : Matrix ι ι ℂ}
    (hA : Commute T A) (hV : Commute T V) (u : ℝ) :
    twistAction (T-A) u V=twistAction A (-u) V := by
  have flip (v : ℝ) : chargeRotation (-A) v = chargeRotation A (-v) := by
    simp [chargeRotation,neg_smul,smul_neg]
  have R : chargeRotation (T-A) u = chargeRotation A (-u)*chargeRotation T u := by
    rw [sub_eq_neg_add,rotation_sum hA.symm.neg_left,flip]
  have R' : chargeRotation (T-A) (-u) = chargeRotation T (-u)*chargeRotation A u := by
    rw [sub_eq_add_neg,rotation_sum hA.neg_right,flip,neg_neg]
  rw [twistAction,R,R',twistAction,neg_neg]
  have H := twistAction_fixed hV u
  unfold twistAction at H
  calc _ = chargeRotation A (-u) * (chargeRotation T u * V * chargeRotation T (-u)) * chargeRotation A u := by simp [Matrix.mul_assoc]
       _ = _ := by rw [H]

theorem finiteTransferLaw_charFun_even {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ=q) (N : ℕ) (t u : ℝ) :
    charFun (finiteTransferLaw hH N t) u = charFun (finiteTransferLaw hH N t) (-u) := by
  let X := leftCharge q N
  let V := spinUnitary d (2*N) t
  have hV : Commute (prefixCharge q (2*N) (2*N)) V :=
    (((totalCharge_commutes q).smul_right Complex.I).smul_right t).exp_right
  have e (v : ℝ) : charFun (finiteTransferLaw hH N t) v =
      trace (twistAction X v V * spinUnitary d (2*N) (-t)) / Fintype.card (Cfg d (2*N)) := by
    rw [finiteTransferLaw,chargeLaw_charFun,spinUnitary_adjoint,neg_neg]
    simp only [twistAction,chargeRotation,Complex.ofReal_neg,neg_mul,X,V]
  rw [e,e]
  apply congrArg (fun z : ℂ => z / Fintype.card (Cfg d (2*N)))
  calc _ = trace (rv (twistAction X u V * spinUnitary d (2*N) (-t))) := (rv_trace _).symm
       _ = trace (twistAction (rv X) u V * spinUnitary d (2*N) (-t)) := by
             simp only [twistAction,rv_mul,rv_rotation,V,rv_unitary]
       _ = _ := by rw [rv_left_charge,complement_twist (commute_total_left q N) hV]

theorem finiteTransferLaw_symmetric {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ=q) (N : ℕ) (t : ℝ) :
    (finiteTransferLaw hH N t).map Neg.neg = finiteTransferLaw hH N t := by
  letI := finiteTransferLaw_prob hH N t
  apply Measure.ext_of_charFun
  funext u
  have E : (Neg.neg : ℝ → ℝ) = ((-1:ℝ) * ·) := by funext x; simp
  rw [E,charFun_map_mul]
  simpa using (finiteTransferLaw_charFun_even hH N t u).symm
end Kpz.Experiment
