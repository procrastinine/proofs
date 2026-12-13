module

public import Mbl.Jacobi.Poles
public import Mathlib.RingTheory.HahnSeries.Summable

/-!
# Weighted residues at simple eigenvalues

Expand in one formal Laurent series at each node. The residue is the
coefficient of degree −1, also for products with poles of arbitrary
order. No complex contours or analytic choices of eigenvectors are
needed to define this functional.
-/

@[expose] public section
noncomputable section

open Finset HahnSeries

namespace Mbl.Jacobi.Poles

variable {I : Type*} {e : I → ℝ}

abbrev Expansions (I : Type*) := I → HahnSeries ℤ ℝ

/-- The spectral parameter in each local expansion. -/
def parameter (e : I → ℝ) : Expansions I :=
  fun i => single 1 1 + single 0 (e i)

private lemma pole_parameter (e : I → ℝ) (i j : I) :
    (parameter e - algebraMap ℝ (Expansions I) (e i)) j =
    single 1 1 + single 0 (e j - e i) := by
  rw [Pi.sub_apply, Pi.algebraMap_apply, HahnSeries.algebraMap_apply,
    show algebraMap ℝ ℝ (e i) = e i from rfl, C_apply, parameter, single_sub, add_sub_assoc]

private lemma pole_ne (e : I → ℝ) (i j : I) :
    (parameter e - algebraMap ℝ (Expansions I) (e i)) j ≠ 0 := by
  rw [pole_parameter]
  intro hz
  have hh := congrArg (fun p : HahnSeries ℤ ℝ => p.coeff 1) hz
  norm_num [coeff_add, coeff_single] at hh

private lemma regular_coeff {i j : I} (h : e j ≠ e i) (k : ℕ) :
    ((((parameter e - algebraMap ℝ (Expansions I) (e i))⁻¹ ^ k) j)).coeff (-1) = 0 := by
  let v := (parameter e - algebraMap ℝ (Expansions I) (e i)) j
  have hv : v ≠ 0 := pole_ne e i j
  have hv' : v.coeff 0 ≠ 0 := by
    unfold v
    rw [pole_parameter, coeff_add, coeff_single_of_ne (by decide : (0:ℤ) ≠ 1),
      coeff_single_same, zero_add]
    exact sub_ne_zero.mpr h
  have ho : 0 ≤ (v⁻¹).order := by
    have hh := order_mul hv (inv_ne_zero hv)
    rw [mul_inv_cancel₀ hv, order_one] at hh
    have := order_le_of_coeff_ne_zero hv'
    omega
  change (v⁻¹ ^ k).coeff (-1) = 0
  apply coeff_eq_zero_of_lt_order
  rw [order_pow]
  exact lt_of_lt_of_le (by decide : (-1:ℤ) < 0) (nsmul_nonneg ho _)

private lemma own_pole (e : I → ℝ) (i : I) :
    ((parameter e - algebraMap ℝ (Expansions I) (e i))⁻¹) i = single (-1) 1 := by
  rw [Pi.inv_apply, pole_parameter, sub_self, single_eq_zero, add_zero, inv_single, inv_one]

def weighted [Fintype I] (d : I → ℝ) : Expansions I →ₗ[ℝ] ℝ where
  toFun f := ∑ i, d i * (f i).coeff (-1)
  map_add' f g := by simp only [Pi.add_apply, coeff_add, mul_add, sum_add_distrib]
  map_smul' r f := by
    simp only [Pi.smul_apply, coeff_smul, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Simultaneous expansions at all poles, for arbitrary real residue weights. -/
def laurent [Fintype I] (he : Function.Injective e) (d : I → ℝ) : Poles e d (Expansions I) where
  z := parameter e
  g i := (parameter e - algebraMap ℝ (Expansions I) (e i))⁻¹
  L := weighted d
  inv i := by
    funext j
    rw [Pi.mul_apply, Pi.inv_apply, Pi.one_apply]
    exact mul_inv_cancel₀ (pole_ne e i j)
  simple i := by
    change ∑ j, d j * (((parameter e - algebraMap ℝ (Expansions I) (e i))⁻¹) j).coeff (-1) = _
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => by
      have hh := regular_coeff (he.ne hj) 1
      rw [pow_one] at hh
      rw [hh, mul_zero]), own_pole, coeff_single_same, mul_one]
  higher i k := by
    change ∑ j, d j * (((parameter e - algebraMap ℝ (Expansions I) (e i))⁻¹ ^ (k+2)) j).coeff (-1) = _
    refine sum_eq_zero fun j _ => mul_eq_zero_of_right _ ?_
    by_cases hj : j = i
    · subst j
      rw [Pi.pow_apply, own_pole, single_pow, coeff_single_of_ne]
      rw [nsmul_eq_mul]
      omega
    · exact regular_coeff (he.ne hj) _

end Mbl.Jacobi.Poles
