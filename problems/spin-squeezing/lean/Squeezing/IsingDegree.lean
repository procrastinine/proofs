module

public import Squeezing.IsingReadout

@[expose] public section

/-!
# A lower bound from the average degree of the interaction graph
-/

noncomputable section
namespace Squeezing.Ising
open ChainOperators Exchange Mixed ThermalQuench
open scoped InnerProductSpace
variable {N : ℕ} {S T : Finset (Fin N)} {i j k : Fin N}
  {p r q s t m u v w a b x y z : ℝ}

namespace Angles
variable (d : Angles N)

def degree := (∑ i, ((Finset.univ.filter (fun j => d.K i j ≠ 0)).card : ℝ)) / N
def strength := d.mass/N
def responseMean := (∑ i, d.totalSlope i)/N

theorem degree_nn : 0 ≤ d.degree := by unfold degree; positivity

theorem degree_count (hn : 0 < N) :
    ∑ z : Fin N × Fin N, (if d.K z.1 z.2 ≠ 0 then (1:ℝ) else 0)^2 = N*d.degree := by
  rw [degree,mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0),Fintype.sum_prod_type]
  simp only [ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0),Finset.sum_boole]

theorem slope_sum : ∑ z : Fin N × Fin N, d.slope z.1 z.2 ^ 2 ≤ N-d.mass := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun j _ => d.column j
  simpa only [mass,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] using hh

theorem mass_le : d.mass ≤ N := by
  have hh : 0 ≤ (N:ℝ)-d.mass :=
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)).trans d.slope_sum
  exact sub_nonneg.mp hh

theorem strength_le : d.strength ≤ 1 := by
  by_cases hn : N=0
  · simp [strength,hn]
  exact (div_le_one (by positivity : (0:ℝ)<N)).mpr d.mass_le

theorem response_budget (hn : 0 < N) :
    d.responseMean^2 ≤ d.degree*(1-d.strength) := by
  have hs (i j) : (if d.K i j ≠ 0 then (1:ℝ) else 0) * d.slope i j = d.slope i j := by
    split
    · exact one_mul _
    next h => rw [zero_mul,show d.slope i j = 0 from by_contra fun h' => h (d.link h')]
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun z : Fin N × Fin N => if d.K z.1 z.2 ≠ 0 then (1:ℝ) else 0)
    (fun z => d.slope z.1 z.2)
  simp only [hs,d.degree_count hn] at hh
  have ht := hh.trans (mul_le_mul_of_nonneg_left d.slope_sum
    (mul_nonneg (Nat.cast_nonneg _) d.degree_nn))
  rw [Fintype.sum_prod_type] at ht
  rw [responseMean,div_pow,div_le_iff₀ (by positivity)]
  refine ht.trans_eq ?_
  rw [strength]
  field_simp

theorem degree_scale_le (t : ℝ) : (d.scale t).degree ≤ d.degree := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro j hj
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  exact right_ne_zero_of_mul (show t*d.K i j ≠ 0 from (Finset.mem_filter.mp hj).2)

end Angles

end Squeezing.Ising
