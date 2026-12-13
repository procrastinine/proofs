module

public import Squeezing.WeakAxisPairsLine

@[expose] public section

/-!
# The weighted two-site trace on an arbitrary ordering

For every destination and any distinct starting sites, one can move
one of the sites to the destination while avoiding the other site.
Averaging over destinations uses only the two incident weight bounds.
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} {b : ℕ} {g a h : ℝ} {v w : Space N}

namespace Pairs
open Radius (occ occ_star occ_eval occ_sq occ_nn occ_commute number number_eval number_nn move)
open GibbsSymmetry (mul_scalar scalar_mul)
variable {W : Mat N} {i j k l : Fin N} {ℓ : ℝ}
variable {r : ℕ} {t : ℝ}
namespace Line


variable (F : Fin N → Fin N → ℝ) (E : Fin N → Fin r → ℝ)

def contribution (t : ℝ) (i : Fin N) :=
  (∑ j, F i j^2)/(N:ℝ) + paid F E t i

theorem contribution_nn (ht : 0 < t) (i : Fin N) : 0 ≤ contribution F E t i :=
  add_nonneg (by positivity) (paid_nn F E ht i)

variable {F E} {q : Fin (r+1) ≃ Fin N}

theorem average (h : Estimate q F E) (ht : 0 < t) (hn : i ≠ j) :
    F i j^2 ≤ contribution F E t i + contribution F E t j := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hh := sum_le_sum (s := univ) fun k _ => compare_pair h ht hn k
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  apply (mul_le_mul_iff_right₀ hp).mp
  unfold contribution
  rw [mul_add,mul_add,mul_add,mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne']
  linarith only [hh]

theorem integrate (hw : Regular W) (h : Estimate q F E) (ht : 0 < t) :
    ∑ i, ∑ j, |W i j| * F i j^2 ≤
      (2/(N:ℝ)+2/t)*(∑ i, ∑ j, F i j^2) + 8*t*∑ i, ∑ e, E i e^2 := by
  let c := contribution F E t
  have he (i j : Fin N) :
      |W i j| * F i j^2 ≤ |W i j| * c i + |W i j| * c j := by
    by_cases hn : i = j
    · subst i
      simp [hw.hollow]
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (average h ht hn) (abs_nonneg _)
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => he i j).trans ?_
  have h₁ (i : Fin N) : ∑ j, |W i j| * c i ≤ c i := by
    rw [←sum_mul]
    exact mul_le_of_le_one_left (contribution_nn F E ht i) (hw.rows i)
  have h₂ (i : Fin N) : ∑ j, |W j i| * c i ≤ c i := by
    rw [←sum_mul]
    exact mul_le_of_le_one_left (contribution_nn F E ht i) (hw.cols i)
  simp only [sum_add_distrib]
  rw [sum_comm (f:=fun i j => |W i j| * c j)]
  refine (add_le_add (sum_le_sum fun i _ => h₁ i) (sum_le_sum fun i _ => h₂ i)).trans_eq ?_
  simp only [c,contribution,paid,sum_add_distrib,←sum_div,←mul_sum]
  ring

end Line
end Pairs
end Squeezing.WeakAxis
