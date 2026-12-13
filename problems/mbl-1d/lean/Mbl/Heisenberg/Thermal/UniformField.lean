module

public import Mbl.Heisenberg.Thermal.Nonzero
public import Mbl.Heisenberg.Thermal.Flip

/-!
# Response to a uniform field

A uniform field changes the Hamiltonian by a scalar multiple of the
total number of up spins, up to a constant. This number commutes with
the open-chain Hamiltonian, so the derivative of the magnetization is
exactly a connected expectation in the unperturbed Gibbs state.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {Λ : Finset ℤ} {G V : Op Λ}

lemma density_derivative (hc : Commute G V) (β x : ℝ) :
    HasDerivAt (fun t : ℝ => exp ((-β) • (G + t • V)))
      (exp ((-β) • (G + x • V)) * ((-β) • V)) x := by
  let : NormedAlgebra ℚ (Op Λ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have he (t : ℝ) : exp ((-β) • (G + t • V)) =
      exp ((-β) • G) * exp (t • ((-β) • V)) := by
    rw [smul_add,smul_comm (-β) t,exp_add_of_commute
      (((hc.smul_left (-β)).smul_right (-β)).smul_right t)]
  simp_rw [he,mul_assoc]
  exact (hasDerivAt_exp_smul_const _ _).const_mul _

lemma gibbs_derivative (hc : Commute G V) (β x : ℝ)
    (hG : IsSelfAdjoint (G + x • V)) (X : Op Λ) :
    HasDerivAt (fun t : ℝ => gibbs (G + t • V) β X)
      ((-β) • (gibbs (G + x • V) β (V*X) -
        gibbs (G + x • V) β X * gibbs (G + x • V) β V)) x := by
  let tr := (Matrix.traceLinearMap (Config Λ) ℝ ℂ).toContinuousLinearMap
  let P := exp ((-β) • (G + x • V))
  have hh := density_derivative hc β x
  have h₁ : HasDerivAt (fun t : ℝ => trace (exp ((-β) • (G + t • V)) * X))
      (trace (P * ((-β) • V) * X)) x :=
    tr.hasFDerivAt.comp_hasDerivAt x (hh.mul_const X)
  have h₂ : HasDerivAt (fun t : ℝ => trace (exp ((-β) • (G + t • V))))
      (trace (P * ((-β) • V))) x :=
    tr.hasFDerivAt.comp_hasDerivAt x hh
  have hp : trace P ≠ 0 := partition_ne hG β
  refine (h₁.div h₂ hp).congr_deriv ?_
  change (trace (P * ((-β) • V) * X) * trace P - trace (P * X) *
    trace (P * ((-β) • V))) / trace P ^ 2 =
      (-β) • (trace (P * (V*X)) / trace P - trace (P*X) / trace P * (trace (P*V) / trace P))
  rw [mul_smul_comm,smul_mul_assoc,mul_assoc,trace_smul,trace_smul]
  simp only [Complex.real_smul]
  field_simp

def uniformShift (Λ : Finset ℤ) (W : ℝ) : Op Λ :=
  W • (charge Λ Λ - ((Λ.card:ℝ)/2) • (1:Op Λ))

lemma uniformShift_eq_sum (Λ : Finset ℤ) (W : ℝ) :
    uniformShift Λ W = ∑ i ∈ Λ, (W/2) • Z Λ i := by
  have he : ((Λ.card:ℝ)/2) • (1:Op Λ) = ∑ _ ∈ Λ, (1/2:ℝ) • (1:Op Λ) := by
    rw [sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_one_div]
  rw [uniformShift,charge,he,← sum_sub_distrib,Finset.smul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [number,ite_eq_left hi,show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,
    Complex.coe_smul,smul_add,add_sub_cancel_left,smul_smul,mul_one_div]

lemma uniform_H (Λ : Finset ℤ) (W x : ℝ) :
    H Λ W (fun _ => x) = H Λ W (fun _ => 0) + x • uniformShift Λ W := by
  rw [H,H,uniformShift_eq_sum,Finset.smul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.coe_smul,mul_zero,zero_div,Complex.ofReal_zero,zero_smul,
    add_zero,smul_smul,show W*x/2 = x*(W/2) by ring]

lemma commute_uniform (n : ℕ) (W : ℝ) :
    Commute (H (box n) W (fun _ => 0)) (uniformShift (box n) W) := by
  rw [uniformShift,charge_box]
  exact ((left_commute_H_of_end _ _ _ (by simp [box])).sub_right
    ((Commute.one_right _).smul_right _)).smul_right _

def magnetization (n : ℕ) (W β x : ℝ) :=
  (gibbs (H (box n) W (fun _ => x)) β (Z (box n) 0)).re

theorem magnetization_derivative (n : ℕ) (W β x : ℝ) :
    HasDerivAt (magnetization n W β)
      (-β*W*totalResponse (box n) W (fun _ => x) β) x := by
  let Λ := box n
  have hG := H_selfAdjoint Λ W (fun _ => x)
  have hh := gibbs_derivative (commute_uniform n W) β x
    (by rw [← uniform_H]; exact hG) (Z Λ 0)
  simp_rw [← uniform_H] at hh
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hh).congr_deriv ?_
  let G := H Λ W (fun _ => x)
  let A := uniformShift Λ W
  change ((-β) • (gibbs G β (A * Z Λ 0) - gibbs G β (Z Λ 0) * gibbs G β A)).re = _
  have he : gibbs G β (A * Z Λ 0) - gibbs G β (Z Λ 0) * gibbs G β A =
      response Λ W (fun _ => x) β A := by
    change _ = gibbs G β (A * centered G β (Z Λ 0))
    rw [centered,mul_sub,mul_smul_comm,mul_one,gibbs_sub,gibbs_smul_real,
      Complex.real_smul,gibbs_real hG _ (Z_selfAdjoint _ _)]
  rw [he,Complex.smul_re,smul_eq_mul]
  unfold A uniformShift
  rw [← Complex.coe_smul,← Complex.coe_smul,map_smul,map_sub,map_smul,response_one,
    smul_zero,sub_zero,Complex.coe_smul,Complex.smul_re,smul_eq_mul,mul_assoc]
  rfl

/-- A vanishing response for every homogeneous field would force the
magnetization to be constant in the thermodynamic limit. -/
theorem nonzero_homogeneous {W β : ℝ} (hW : W ≠ 0) (hb : β ≠ 0) :
    ∃ x : ℝ, susceptibility W (fun _ => x) β ≠ 0 := by
  by_contra! hz
  let x := (5+16*|β|)/(β*W)
  obtain ⟨D,_,hd⟩ := susceptibility_estimate W β (abs_nonneg x) (by norm_num : 0 < 1)
  obtain ⟨d,hD⟩ := exists_nat_gt (|-β*W| * D * ‖-x-x‖)
  let n := 3*d+3
  let f := magnetization n W β
  let g := fun t : ℝ => -β*W*totalResponse (box n) W (fun _ => t) β
  let S := Set.Icc (-|x|) |x|
  have hs : Convex ℝ S := convex_Icc _ _
  have hg (t : ℝ) (ht : t ∈ S) : ‖g t‖ ≤ |-β*W| * (D/((d:ℝ)+1)) := by
    have he := hd (ω := fun _ => t) (fun _ => abs_le.mpr ht) (le_rfl : 3*d+3 ≤ n)
    rw [hz,zero_sub,abs_neg,pow_one] at he
    unfold g
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
  have hx : x ∈ S := abs_le.mp le_rfl
  have hx' : -x ∈ S := abs_le.mp (abs_neg x).le
  have hf : ∀ t ∈ S, HasDerivWithinAt f (g t) S t :=
    fun t _ => (magnetization_derivative n W β t).hasDerivWithinAt
  have hm := hs.norm_image_sub_le_of_norm_hasDerivWithin_le hf hg hx hx'
  have h₁ : f x ≤ -(1/2) := by
    simpa only [f,x,magnetization,one_mul] using large_field_sign hW hb (box_center n)
      (by norm_num : (1:ℝ)^2 = 1)
  have h₂ : -f (-x) ≤ -(1/2) := by
    simpa only [f,x,magnetization,neg_one_mul,neg_div] using large_field_sign hW hb (box_center n)
      (by norm_num : (-1:ℝ)^2 = 1)
  have he : 1 ≤ ‖f (-x) - f x‖ := by
    rw [Real.norm_eq_abs]
    exact (show 1 ≤ f (-x) - f x by linarith).trans (le_abs_self _)
  have hh := he.trans hm
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hh
  linarith

lemma totalResponse_congr (W β : ℝ) {ω ω' : ℤ → ℝ} (h : ∀ i ∈ Λ, ω i = ω' i) :
    totalResponse Λ W ω β = totalResponse Λ W ω' β := by
  have he : H Λ W ω = H Λ W ω' := by
    rw [H,H]
    refine sum_congr rfl fun i hi => ?_
    rw [h i hi]
  rw [totalResponse,totalResponse,response_expand,response_expand,he]

/-- Fixing finitely many fields to a common value suffices to ensure
a nonzero response, uniformly over all bounded exterior configurations. -/
theorem nonzero_on_box {W β : ℝ} (hW : W ≠ 0) (hb : β ≠ 0) :
    ∃ (x : ℝ) (S : Finset ℤ), ∀ ω : ℤ → ℝ,
      (∀ i ∈ S, ω i = x) → (∀ i ∉ S, |ω i| ≤ 1) → susceptibility W ω β ≠ 0 := by
  obtain ⟨x,hx⟩ := nonzero_homogeneous hW hb
  let B := max |x| 1
  have hB : 0 ≤ B := zero_le_one.trans (le_max_right _ _)
  obtain ⟨D,_,hd⟩ := susceptibility_estimate W β hB (by norm_num : 0 < 1)
  obtain ⟨d,hD⟩ := ((tendsto_poly_zero D (by norm_num : 0 < 1)).eventually
    (gt_mem_nhds (half_pos (abs_pos.mpr hx)))).exists
  let n := 3*d+3
  refine ⟨x,box n,?_⟩
  intro ω hi ho he
  have hω (i : ℤ) : |ω i| ≤ B := by
    by_cases h : i ∈ box n
    · rw [hi i h]
      exact le_max_left _ _
    exact (ho i h).trans (le_max_right _ _)
  have hh := hd hω (le_rfl : 3*d+3 ≤ n)
  have ht := hd (ω := fun _ => x) (fun _ => le_max_left _ _) (le_rfl : 3*d+3 ≤ n)
  rw [he,totalResponse_congr W β (ω' := fun _ => x) hi,zero_sub,abs_neg] at hh
  have ha := abs_sub_le (susceptibility W (fun _ => x) β)
    (totalResponse (box n) W (fun _ => x) β) 0
  rw [sub_zero,sub_zero] at ha
  linarith

end Mbl.Heisenberg.Thermal
