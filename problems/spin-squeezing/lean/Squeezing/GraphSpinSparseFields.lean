module

public import Squeezing.GraphSpinSparseGamma
public import Squeezing.GraphEnergyRegularCost

@[expose] public section

/-!
# Column sums and sparse fields after removal of the uniform mode
-/

noncomputable section
namespace Squeezing.GraphSpin.Sparse
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange TowerIdentity
open scoped InnerProductSpace

variable {N l k R : ℕ} {B : Mat N} {b : ℝ} {I J : Finset (Fin N)}

open Finset
variable {P A : Mat N} {c x y r a z : ℝ}

theorem field_add (A B : Mat N) (I : Finset (Fin N)) :
    field (A+B) I = field A I + field B I := by
  apply PiLp.ext
  intro i
  exact Finset.sum_add_distrib

theorem field_smul (B : Mat N) (x : ℝ) (I : Finset (Fin N)) :
    field (x • B) I = x • field B I := by
  apply PiLp.ext
  intro i
  exact (Finset.mul_sum I (fun j => B i j) x).symm

theorem field_total (B : Mat N) (h : ∀ j, ∑ i, B i j = a) (I : Finset (Fin N)) :
    ∑ i, ∑ j ∈ I, B i j = I.card * a := by
  rw [Finset.sum_comm (f:=fun i j => B i j)]
  simp only [h,Finset.sum_const,nsmul_eq_mul]

theorem field_mass (hh : 0 ≤ a) (h : ∀ i j, 0 ≤ B i j)
    (hr : ∀ i, ∑ j, B i j ≤ a) (hc : ∀ j, ∑ i, B i j ≤ a) (I : Finset (Fin N)) :
    ‖field B I‖ ≤ a * Real.sqrt I.card := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [field_sq,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hi (i : Fin N) : (∑ j ∈ I, B i j)^2 ≤ a * ∑ j ∈ I, B i j := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => h i j)).trans (hr i))
      (sum_nonneg fun j _ => h i j)
  refine (sum_le_sum (s:=univ) fun i _ => hi i).trans ?_
  rw [←mul_sum,sum_comm (f:=fun i j => B i j)]
  have ht := sum_le_sum (s:=I) fun j _ => hc j
  rw [sum_const,nsmul_eq_mul] at ht
  exact (mul_le_mul_of_nonneg_left ht hh).trans_eq (by ring)

theorem field_energy (ha : 0 ≤ a) (hc : ∀ j, ∑ i, (B i j)^2 ≤ a) (I : Finset (Fin N)) :
    ‖field B I‖ ≤ Real.sqrt a * I.card := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [field_sq,mul_pow,Real.sq_sqrt ha]
  have hi (i : Fin N) : (∑ j ∈ I, B i j)^2 ≤ (I.card:ℝ) * ∑ j ∈ I, (B i j)^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (fun j => B i j)
  refine (sum_le_sum (s:=univ) fun i _ => hi i).trans ?_
  rw [←mul_sum,sum_comm]
  have ht := sum_le_sum (s:=I) fun j _ => hc j
  rw [sum_const,nsmul_eq_mul] at ht
  exact (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg I.card)).trans_eq (by ring)

theorem field_centered (h : Regular P c) (I : Finset (Fin N)) :
    ‖field (P-uniform N) I‖ ≤ ‖field P I‖ := by
  have hs : ∀ j, ∑ i, P i j = 1 := by
    intro j
    simpa only [h.symm.apply j] using h.rows j
  have ht := field_total P hs I
  rw [mul_one] at ht
  apply le_of_sq_le_sq _ (by positivity)
  rw [field_sq,field_sq]
  have he (i : Fin N) :
      (∑ j ∈ I, (P-uniform N) i j)^2 =
        (∑ j ∈ I, P i j)^2 + (I.card*(N:ℝ)⁻¹)^2 -
          (2*I.card*(N:ℝ)⁻¹) * ∑ j ∈ I, P i j := by
    simp only [Matrix.sub_apply,uniform_apply,sum_sub_distrib,sum_const,nsmul_eq_mul]
    ring
  simp only [he,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,←mul_sum,ht]
  by_cases hn : N=0
  · simp [hn]
  have hn' : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hn
  have he' : (N:ℝ)*(I.card*(N:ℝ)⁻¹)^2 = I.card^2*(N:ℝ)⁻¹ := by field_simp
  rw [he']
  linarith only [show 0 ≤ (I.card:ℝ)^2*(N:ℝ)⁻¹ by positivity]

theorem profile_residual (h : Regular P c) (x : ℝ) (l : ℕ) :
    profile (residual P x) l ≤ |x| * profile P l := by
  apply profile_le
  intro I hi
  rw [GraphEnergy.residual,field_smul,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((field_centered h I).trans (field_le P hi)) (abs_nonneg _)

theorem gamma_residual (h : Regular P c) (x r : ℝ) :
    gamma (residual P x) r ≤ Real.sqrt r * (2 * (|x| * profile P ⌊r⌋₊)) := by
  have he (i) : residual P x i i = x * (0 - (N:ℝ)⁻¹) := by
    simp only [GraphEnergy.residual,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,uniform_apply,h.hollow]
  rw [gamma,mismatch_constant he,add_zero]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (profile_residual h x _) (by norm_num)) (Real.sqrt_nonneg _)

theorem gamma_difference (h : Regular P c) (x y r : ℝ) :
    gamma (residual P y-residual P x) r ≤ Real.sqrt r * (2 * (|y-x| * profile P ⌊r⌋₊)) := by
  have he : residual P y - residual P x = residual P (y-x) := (sub_smul _ _ _).symm
  rw [he]
  exact gamma_residual h _ _

end Squeezing.GraphSpin.Sparse
