module

public import Squeezing.IsingPhases
public import Squeezing.IsingTriple

@[expose] public section

/-!
# The local signal as a weight for cubic correlations

Every identity is polynomial in the sines and cosines of the
couplings. In particular it remains valid if an individual contrast
vanishes.
-/

noncomputable section
namespace Squeezing.Ising
open ChainOperators Exchange Mixed ThermalQuench
open scoped InnerProductSpace
variable {N : ℕ} {S T : Finset (Fin N)} {i j k : Fin N}
  {p r q s t m u v w a b x y z : ℝ}

namespace Angles
variable (d : Angles N)

theorem column (j : Fin N) : ∑ i, d.slope i j ^ 2 ≤ 1 - d.localX j ^ 2 := by
  have h₁ := first_bound (d.sine j)
  simp only [d.response] at h₁
  have h₂ : d.localX j ^ 2 ≤ normSq (d.cosine j) := by
    have he := bessel (g:=fun _ : Unit => (∅:Finset (Fin N))) (by intro i j _; rfl)
      (d.cosine j)
    rwa [Fintype.sum_unique,coeff_empty,d.expectation] at he
  have he : normSq (d.sine j) + normSq (d.cosine j) = 1 := by
    rw [normSq,normSq,←average_add]
    simp only [sine,cosine,Real.sin_sq_add_cos_sq,average_const (law_total N (0:ℝ))]
  linarith only [he,h₁,h₂]

theorem localX_bound (i : Fin N) : |d.localX i| ≤ 1 := by
  have he := d.column i
  have hp : 0 ≤ ∑ j, d.slope j i^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith only [he,hp,sq_abs (d.localX i)]

theorem slope_bound (i j : Fin N) : |d.slope i j| ≤ 1 := by
  have h₁ := d.column j
  have h₂ := Finset.single_le_sum (s:=Finset.univ) (f:=fun k => d.slope k j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith only [h₁,h₂,sq_nonneg (d.localX j),sq_abs (d.slope i j)]

theorem slope_erase (i j : Fin N) :
    d.slope i j =
      Real.cos (d.field j) * (Real.sin (d.K j i) * ∏ l ∈ Finset.univ.erase i, Real.cos (d.K j l)) := by
  rw [slope,trig,←Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  rw [ite_eq_left (Finset.mem_singleton_self _)]
  congr 1
  exact Finset.prod_congr rfl fun l hl => ite_eq_right
    (by simpa only [Finset.mem_singleton] using Finset.ne_of_mem_erase hl)

theorem slope_diag (i : Fin N) : d.slope i i = 0 := by
  rw [slope_erase,d.diag,Real.sin_zero,zero_mul,mul_zero]

theorem rotate (i j : Fin N) :
    d.localX j * Real.sin (d.K i j) = Real.cos (d.K i j) * d.slope i j := by
  rw [d.symm i j,slope_erase,localX,←Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  ring

theorem weighted (i : Fin N) (S : Finset (Fin N)) :
    (∏ j ∈ S, d.localX j)*trig (d.K i) S =
      (∏ j, Real.cos (d.K i j))*(∏ j ∈ S, d.slope i j) := by
  have he (p : Fin N → ℝ) : (∏ j ∈ S, p j) = ∏ j, if j ∈ S then p j else 1 := by
    rw [←Finset.prod_filter,show Finset.univ.filter (· ∈ S) = S by ext; simp]
  rw [he,trig,he (d.slope i),←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j ∈ S
  · simp only [ite_eq_left hj,d.rotate]
  simp [hj]

theorem symmetry (i j : Fin N) :
    d.localX i * d.slope i j = d.localX j * d.slope j i := by
  have h := d.weighted i {j}
  simp only [Finset.prod_singleton] at h
  change _ = d.localX j * (Real.cos (d.field i) * trig (d.K i) {j})
  unfold localX at h ⊢
  linear_combination -Real.cos (d.field i) * h

theorem cubic {t : Three N} (h : different t) (i : Fin N) :
    triple d.localX t * coeff (sites t) (d.sine i) =
      -(d.localX i * triple (d.slope i) t) := by
  rw [d.third i (different_card h),←triple_product h,←triple_product h,localX]
  linear_combination -Real.cos (d.field i) * d.weighted i (sites t)

end Angles

end Squeezing.Ising
