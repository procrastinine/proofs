import Kpz.YangianCorrected.CellSigns
import Kpz.YangianCorrected.MemorySupport

/-!
# The charge of a connected block

For one cell we recover all local corrections to the ordered charge.
For two cells only corrections crossing their common cut survive. A
block containing three or more cells contributes zero to this order.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected
open Axis

namespace Cartesian.Family

variable {ι α : Type} [Fintype α] [DecidableEq α]
variable {F : Family ι (Mat α)} {t : Finset ι} {m l k n L r p s : ℕ} {K : ℝ}

open Kpz.Yangian.Corrected.Symmetric
open Kpz.Yangian.Corrected.Symmetric.Rotation hiding Bounded
variable {d : ℕ}

open CellWord

variable {c : List ℕ}

def across (F : Family ι (Mat α)) (t : Finset ι) (k : ℕ) :=
  ∑ i ∈ t with F.lo i < k ∧ k < F.hi i, F.z i

def charge (F : Family ι (Mat α)) (t : Finset ι) (l k : ℕ) (c : List ℕ) :=
  match c with
  | [] => F.corrected t l k
  | [_] => F.across t k
  | _ => 0

lemma charge_reset (h : F.Tested t r) (hd : r ≤ d+1) (hl : l+d ≤ k) (hn : d ≤ n) :
    F.corrected (F.retained t (memory d k [n] (fun _ => true))) l (k+n) -
    F.corrected (F.retained t (memory d k [n] (fun _ => false))) l (k+n) =
      F.across t k := by
  rw [corrected,corrected,Z,Z,add_sub_add_left_eq_sub]
  simp only [active,retained,across,one_smul,filter_filter,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  have := h.width i hi
  simp only [memory, Bool.false_eq_true,or_false,or_true,↓reduceIte]
  by_cases h₀ : F.lo i < k ∧ k < F.hi i
  · have hr : F.hi i - 1 < k+n := by omega
    simp [hr,not_lt.mpr (show k ≤ F.hi i - 1 by omega),h₀,
      show F.hi i-1-d ≤ F.lo i by omega,show l ≤ F.lo i by omega,
      show F.hi i ≤ k+n by omega,show ¬F.hi i-1-min d (F.hi i-1-k) ≤ F.lo i by omega]
  · rw [ite_eq_right h₀]
    apply sub_eq_zero.mpr
    congr 1
    apply propext
    split_ifs <;> omega

theorem charge_many (hc : 2 ≤ c.length) :
    ∑ i, coefficient c.length i • F.corrected (F.retained t (memory d k c i)) l n = 0 := by
  simp only [corrected,Z,one_smul,active,retained,filter_filter,sum_filter,
    smul_add,Finset.sum_add_distrib,signed_constant,ite_eq_right (by omega : c.length ≠ 0),zero_add]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  apply sum_eq_zero
  intro j _
  exact signed_memory (d:=d) (k:=k) hc (F.hi j - 1)
    (fun o => if F.hi j - 1 - o ≤ F.lo j ∧ l ≤ F.lo j ∧ F.hi j ≤ n then F.z j else 0)

theorem charge_sum (h : F.Tested t r) (hd : r ≤ d+1) (hl : l+d ≤ k)
    (ht : ∀ j ∈ c, d ≤ j) :
    ∑ i, coefficient c.length i •
      F.corrected (F.retained t (memory d k c i)) l (k+c.sum) = F.charge t l k c := by
  match c with
  | [] =>
    simp only [List.sum_nil,Nat.add_zero,memory,retained_all h hd,signed_constant,
      List.length_nil,charge,↓reduceIte]
  | [n] =>
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero,List.length_cons,List.length_nil,
      signed_cons,charge]
    rw [Fintype.sum_unique,coefficient,one_smul]
    convert charge_reset h hd hl (ht n (by simp)) using 1
    congr 4 <;> funext i <;> fin_cases i <;> rfl
  | j::n::c =>
    exact charge_many (by simp)

end Cartesian.Family
end Kpz.Yangian.Corrected

