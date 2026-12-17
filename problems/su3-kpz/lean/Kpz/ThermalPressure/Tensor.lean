import Kpz.ThermalPressure.Exponential
import Kpz.Yangian.LieMetric

/-!
# Polarization over an arbitrary auxiliary register
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


variable {β ι : Type} [Fintype β] [DecidableEq β] [Fintype ι]

def coupled (T : ι → Mat α) (X : ι → Mat β) : Mat (α × β) :=
  ∑ i, T i ⊗ₖ X i

omit [Nonempty α] in
lemma single_tensor (T : ι → Mat α) (X : ι → Mat β) (H : Mat β) (n : ℕ) :
    singleWord (siteHom α β H) (coupled T X) n =
    ∑ i, T i ⊗ₖ singleWord H (X i) n := by
  induction n with
  | zero => simp [singleWord]
  | succ n ih =>
    rw [singleWord,ih,←map_pow]
    simp only [siteHom_apply,coupled,Finset.sum_mul,Finset.mul_sum,←mul_kronecker_mul,
      Matrix.mul_one,Matrix.one_mul,singleWord,kronecker_add,Finset.sum_add_distrib]

omit [Nonempty α] in
lemma double_tensor (T : ι → Mat α) (X : ι → Mat β) (H : Mat β) (n : ℕ) :
    doubleWord (siteHom α β H) (coupled T X) (coupled T X) n =
    ∑ i, ∑ j, (T i * T j) ⊗ₖ doubleWord H (X i) (X j) n := by
  induction n with
  | zero => simp [doubleWord]
  | succ n ih =>
    rw [doubleWord,ih,single_tensor,Finset.sum_mul,Finset.sum_mul]
    simp only [siteHom_apply,coupled,Finset.sum_mul,Finset.mul_sum,←mul_kronecker_mul,
      Matrix.mul_one,doubleWord,kronecker_add,Finset.sum_add_distrib]

omit [Nonempty α] in
lemma first_trace {T : ι → Mat α} (ht : ∀ i, ntr (T i) = 0)
    (X : ι → Mat β) (H : Mat β) (n : ℕ) :
    ntr (partialFirst (siteHom α β H) (coupled T X) n) = 0 := by
  simp only [partialFirst,single_tensor,ntr_sum,ntr_smul,ntr_kronecker,ht,
    zero_mul,mul_zero,Finset.sum_const_zero]

omit [Nonempty α] in
lemma second_trace [DecidableEq ι] {T : ι → Mat α} {r : ℂ}
    (ht : ∀ i j, ntr (T i * T j) = if i = j then r else 0)
    (X : ι → Mat β) (H : Mat β) (n : ℕ) :
    ntr (partialSecond (siteHom α β H) (coupled T X) (coupled T X) n) =
    r * ∑ i, ntr (partialSecond H (X i) (X i) n) := by
  simp only [partialSecond,double_tensor,ntr_smul,ntr_sum,ntr_kronecker,ht,
    ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Nonempty α] [DecidableEq α] [DecidableEq β] in
lemma ntr_partial (X : Mat (α × β)) : ntr (ptrA X) = ntr X := by
  simp only [ntr,trace,diag_apply,ptrA,Fintype.card_prod,Nat.cast_mul,
    mul_inv,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum,mul_assoc]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Nonempty α] in
lemma single_partial {X : Mat (α × β)} (hx : ptrA X = 0) (H : Mat β) (n : ℕ) :
    ptrA (singleWord (siteHom α β H) X n) = 0 := by
  induction n with
  | zero => rw [singleWord];ext;simp [CurrentBound.ptrA]
  | succ n ih =>
    rw [singleWord,Rows.ptrA_add,ptrA_mul_siteHom,ih,←map_pow,ptrA_siteHom_mul,hx,
      Matrix.zero_mul,Matrix.mul_zero,zero_add]

omit [Nonempty α] in
lemma first_zero {X : Mat (α × β)} (hx : ptrA X = 0) (H : Mat β) (n : ℕ) :
    ntr (partialFirst (siteHom α β H) X n) = 0 := by
  rw [partialFirst,ntr_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [ntr_smul,←ntr_partial,single_partial hx,ntr_zero,mul_zero]

end Kpz.ThermalPressure
