module

public import Quench.Thermal.Towers.Bootstrap

/-!
# From a level count to a summable power

A positive difference of successive gamma ratios gives a discrete
integral of the counting function. Reversing the order of summation
proves summability with any strictly larger decay exponent. Only the
larger of the two levels needs to carry the entire decay.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

open Finset

def triangle (n : ℕ) :=
  ((range (n+1)) ×ˢ (range (n+1))).filter (fun p => p.1 + p.2 ≤ n)

theorem mem_triangle (p : ℕ × ℕ) (n : ℕ) : p ∈ triangle n ↔ p.1+p.2 ≤ n := by
  simp only [triangle,mem_filter,mem_product,Finset.mem_range]
  omega

def Growth (ν : Matrix) (u : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ n, ∑ p ∈ triangle n, ν p.1 p.2 ≤ C * J n ^ u

def radial (v : ℝ) (i j : ℕ) := J (max i j) ^ (-v)

variable {u v : ℝ} {ν μ : Matrix}

theorem Growth.mono (h : Growth ν u) (hh : ∀ i j, μ i j ≤ ν i j) : Growth μ u := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun n => (sum_le_sum fun p _ => hh p.1 p.2).trans (h n)⟩

private def countWeight (v : ℝ) (i : ℕ) := R 1 (1+v) i - R 1 (1+v) (i+1)

private theorem countWeight_eq (hv : 0 < v) (i : ℕ) :
    countWeight v i = v * R 1 (2+v) i := by
  rw [countWeight,R_succ zero_lt_one (by positivity),R,R,show G (2+v) i = Gamma ((i:ℝ)+(2+v)) from rfl,
    show (i:ℝ)+(2+v) = i+(1+v)+1 by ring,
    Gamma_add_one (by positivity : (i:ℝ)+(1+v) ≠ 0)]
  change G 1 i / G (1+v) i - _ = v * (G 1 i / (((i:ℝ)+(1+v))*G (1+v) i))
  field_simp
  ring

private theorem countWeight_pos (hv : 0 < v) (i : ℕ) : 0 < countWeight v i := by
  rw [countWeight_eq hv]
  exact mul_pos hv (R_pos zero_lt_one (by positivity) _)

private theorem countWeight_sum (hv : 0 < v) (n : ℕ) :
    HasSum (fun j => if n ≤ j then countWeight v j else 0) (R 1 (1+v) n) := by
  have hp : Power (R 1 (1+v)) (1-(1+v)) := R_power zero_lt_one (by positivity)
  have h := hp.decay (by linarith)
  rw [← hasSum_nat_add_iff' n]
  have hh := (h.comp (tendsto_add_atTop_nat n)).const_sub (R 1 (1+v) n)
  rw [sub_zero] at hh
  simp only [Nat.le_add_left,ite_true]
  rw [sum_eq_zero (fun j hj => ite_eq_right (not_le.mpr (Finset.mem_range.mp hj))),sub_zero]
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun j => (countWeight_pos hv _).le) _).mpr
    (hh.congr fun m => ?_)
  have he := sum_range_sub' (fun k => R 1 (1+v) (k+n)) m
  simpa only [zero_add,Function.comp_apply,countWeight,add_right_comm _ 1 n] using he.symm

private def countTerm (ν : Matrix) (v : ℝ) (p : ℕ × ℕ × ℕ) :=
  if p.2.1 + p.2.2 ≤ p.1 then ν p.2.1 p.2.2 * countWeight v p.1 else 0

private theorem countTerm_sum (hν : Positive ν) (hu : Growth ν u) (hv : 0 < v)
    (huv : u < v) : Summable (countTerm ν v) := by
  obtain ⟨C,hC,h⟩ := hu
  have hp : 0 ≤ countTerm ν v := by
    intro p
    unfold countTerm
    split
    · exact mul_nonneg (hν.nonneg _ _) (countWeight_pos hv _).le
    exact le_rfl
  have hh (i : ℕ) : HasSum (fun p => countTerm ν v (i,p))
      ((∑ p ∈ triangle i, ν p.1 p.2) * countWeight v i) := by
    rw [sum_mul]
    have hg : HasSum (fun p => countTerm ν v (i,p)) (∑ p ∈ triangle i, countTerm ν v (i,p)) :=
      hasSum_sum_of_ne_finset_zero fun p hp => ite_eq_right (mt (mem_triangle p i).mpr hp)
    convert hg using 1
    exact sum_congr rfl fun p hp => (ite_eq_left ((mem_triangle p i).mp hp)).symm
  rw [summable_prod_of_nonneg hp]
  refine ⟨fun i => (hh i).summable,?_⟩
  have hm := ((power_J u).mul (R_power zero_lt_one
    (by positivity : 0 < 2+v))).sum (by linarith)
  refine Summable.of_nonneg_of_le (fun i => tsum_nonneg fun _ => hp _) (fun i => ?_)
    (hm.mul_left (C*v))
  rw [(hh i).tsum_eq]
  refine (mul_le_mul_of_nonneg_right (h i) (countWeight_pos hv i).le).trans_eq ?_
  rw [countWeight_eq hv]
  ring

theorem Growth.summable (hu : Growth ν u) (hν : Positive ν) (hv : 0 < v) (huv : u < v) :
    FiniteTest ν (radial v) := by
  have hh := (Equiv.prodComm _ _).summable_iff.mpr (countTerm_sum hν hu hv huv)
  have ht : Summable (fun p : ℕ × ℕ => ν p.1 p.2 * R 1 (1+v) (p.1+p.2)) := by
    refine hh.prod.congr fun p => ?_
    have he := (countWeight_sum hv (p.1+p.2)).mul_left (ν p.1 p.2)
    exact (he.congr_fun fun n => by
      change countTerm ν v (n,p) = _
      simp [countTerm,mul_ite]).tsum_eq
  obtain ⟨C,hC,h⟩ := (R_power zero_lt_one (by positivity : 0 < 1+v)).lower
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (hν.nonneg _ _)
    (rpow_pos_of_pos (J_pos _) _).le) (fun p => ?_) (ht.mul_left ((2:ℝ)^v*C))
  rw [term,radial,mul_left_comm _ (ν p.1 p.2)]
  apply mul_le_mul_of_nonneg_left _ (hν.nonneg _ _)
  have hj : J (p.1+p.2) ≤ 2*J (max p.1 p.2) := by
    unfold J
    rw [Nat.cast_add]
    have hh : p.1+p.2 ≤ 2*max p.1 p.2 := by omega
    have ht : (p.1:ℝ)+p.2 ≤ 2*(max p.1 p.2:ℕ) := by exact_mod_cast hh
    linarith
  have he := rpow_le_rpow_of_nonpos (J_pos _) hj (neg_nonpos.mpr hv.le)
  rw [mul_rpow (by norm_num) (J_pos _).le,rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at he
  rw [mul_assoc]
  refine ((inv_mul_le_iff₀ (by positivity : 0 < (2:ℝ)^v)).mp he).trans ?_
  exact mul_le_mul_of_nonneg_left (by simpa using h (p.1+p.2)) (by positivity)

end Quench.Tower
end
