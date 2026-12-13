module

public import Squeezing.GraphSpinSparseBasis

@[expose] public section

/-!
# The axial energy change on adding a reversed spin
-/

noncomputable section
namespace Squeezing.GraphSpin.Sparse
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange TowerIdentity
open scoped InnerProductSpace

variable {N l k R : ℕ} {B : Mat N} {b : ℝ} {I J : Finset (Fin N)}

open ProductEnergy (raising)
variable {v : Space N} {x : Config N} {i : Fin N}

def axial (x : Config N) (i : Fin N) := 1/2-down i x

def energy (B : Mat N) (x : Config N) := ∑ i, ∑ j, B i j * axial x i * axial x j

def rowOffset (B : Mat N) (b : ℝ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i => B i i - (∑ j, B i j) - b

def rowMismatch (B : Mat N) (b : ℝ) := ‖rowOffset B b‖

theorem rowMismatch_sq (B : Mat N) (b : ℝ) :
    rowMismatch B b ^ 2 = ∑ i, (B i i - (∑ j, B i j) - b)^2 := by
  rw [rowMismatch,EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  rfl

theorem rowMismatch_eq (B : Mat N) (hc : ∀ i, ∑ j, B i j = 0) (b : ℝ) :
    rowMismatch B b = mismatch B b := by
  have he : rowOffset B b = fluctuation B b := by
    apply PiLp.ext
    intro i
    change B i i - (∑ j, B i j) - b = _
    rw [hc,sub_zero]
    rfl
  rw [rowMismatch,he,mismatch]

theorem site_apply (i : Fin N) (v : Space N) (x : Config N) :
    site Z i v x = (axial x i:ℂ) * v x := by
  have he := Function.update_eq_self i x
  rw [site,smul_apply,PiLp.smul_apply,smul_eq_mul,localOp_apply,Fintype.sum_bool]
  cases h : x i <;> rw [h] at he <;> simp [Z,OAT.sign,he,axial,down,h]
  ring

theorem energy_apply (B : Mat N) (v : Space N) (x : Config N) :
    component Z B v x = (energy B x:ℂ) * v x := by
  simp only [component,sum_apply,coordinate_sum,smul_apply,mul_apply_eq_comp,
    PiLp.smul_apply,smul_eq_mul,site_apply,energy,Complex.ofReal_sum,Complex.ofReal_mul,
    Finset.sum_mul,mul_assoc]

theorem axial_flip (h : x i = true) (j : Fin N) :
    axial (flip i x) j = axial x j - if j=i then (1:ℝ) else 0 := by
  by_cases hj : j=i
  · subst j
    norm_num [axial,down,ChainOperators.flip,h]
  simp [axial,down,ChainOperators.flip,hj]

theorem energy_increment (hs : B.IsSymm) (h : x i = true) :
    energy B (flip i x) - energy B x = B i i - 2*(∑ j, B i j * axial x j) := by
  have ha (u w p q r : ℝ) : u*(w-p)*(q-r) - u*w*q = u*p*r-u*p*q-u*w*r := by ring
  have hh (j : Fin N) : B j i = B i j := hs.apply i j
  rw [energy,energy,←Finset.sum_sub_distrib]
  simp only [axial_flip h,←Finset.sum_sub_distrib,ha]
  simp only [mul_ite,ite_mul,zero_mul,mul_zero,mul_one,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_ite_irrel,Finset.sum_const_zero,hh]
  ring

theorem axial_sum (B : Mat N) (x : Config N) (i : Fin N) :
    ∑ j, B i j * axial x j = (∑ j, B i j)/2 - field B (reversed x) i := by
  have he : field B (reversed x) i = ∑ j, B i j * down j x := by
    change ∑ j ∈ Finset.univ.filter (fun j => x j = false), B i j = _
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases h : x j <;> simp [down,h]
  rw [he]
  simp only [axial,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul]
  ring

def coefficient (B : Mat N) (b : ℝ) (I : Finset (Fin N)) :=
  (2:ℝ) • field B I + rowOffset B b

theorem coefficient_eq (hs : B.IsSymm) (h : x i = true) (b : ℝ) :
    energy B (flip i x) - energy B x - b = coefficient B b (reversed x) i := by
  rw [energy_increment hs h,axial_sum]
  change _ = 2 * field B (reversed x) i + (B i i - (∑ j, B i j) - b)
  ring

theorem coefficient_bound (B : Mat N) (b : ℝ) (h : I.card ≤ l) :
    ‖coefficient B b I‖ ≤ 2 * profile B l + rowMismatch B b := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (field_le B h) (by norm_num)) _

end Squeezing.GraphSpin.Sparse
