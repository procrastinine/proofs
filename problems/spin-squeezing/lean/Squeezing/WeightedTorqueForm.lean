module

public import Squeezing.WeightedTorqueSecond

@[expose] public section

/-!
# Matrix elements of quadratic spin interactions

A bound on each of two arrays controls the form of the sum of their
products. Symmetry of the coupling lets us mix either the first or
the second array, so a factor with no derivatives becomes a field.
-/

noncomputable section
namespace Squeezing.WeightedTorque

open ChainOperators GuardHilbert GraphEnergy HybridCasimir SpinTraces OAT
open GraphDynamics TowerIdentity
open Finset
open scoped InnerProductSpace

variable {N : ℕ} {W P : Mat N} {A B C : Single} {T : Op N} {a b : ℝ}

variable {F G : Fin N → Op N} {U : Op N}

structure FormBound (W : Mat N) (T : Op N) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  estimate : ∀ u v : Space N, ‖⟪u,T v⟫_ℂ‖ ≤ a*((fieldForm W u+fieldForm W v)/2)

namespace FormBound

theorem mono (h : FormBound W T a) (hab : a ≤ b) : FormBound W T b := by
  refine ⟨h.nonneg.trans hab,fun u v => (h.estimate u v).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hab (div_nonneg
    (add_nonneg (form_nonneg _ _) (form_nonneg _ _)) (by norm_num))

theorem eval (h : FormBound W T a) (v : Space N) : |expval T v| ≤ a*fieldForm W v := by
  refine (Complex.abs_re_le_norm _).trans ?_
  simpa only [add_self_div_two] using h.estimate v v

theorem add (h : FormBound W T a) (j : FormBound W U b) :
    FormBound W (T+U) (a+b) := by
  refine ⟨add_nonneg h.nonneg j.nonneg,fun u v => ?_⟩
  rw [add_apply,inner_add_right,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.estimate _ _) (j.estimate _ _))

theorem neg (h : FormBound W T a) : FormBound W (-T) a := by
  refine ⟨h.nonneg,fun u v => ?_⟩
  rw [neg_apply,inner_neg_right,norm_neg]
  exact h.estimate _ _

theorem scale (h : FormBound W T a) (z : ℂ) : FormBound W (z • T) (‖z‖*a) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.nonneg,fun u v => ?_⟩
  rw [smul_apply,inner_smul_right,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.estimate u v) (norm_nonneg _)

theorem real_scale (h : FormBound W T a) (r : ℝ) : FormBound W ((r:ℂ) • T) (|r| *a) := by
  simpa only [Complex.norm_real,Real.norm_eq_abs] using h.scale (r:ℂ)

end FormBound

theorem form_products (hf : ArrayBound W (fun i => star (F i)) a) (hg : ArrayBound W G b) :
    FormBound W (∑ i, F i*G i) (a*b) := by
  refine ⟨mul_nonneg hf.nonneg hg.nonneg,fun u v => ?_⟩
  rw [sum_apply,inner_sum]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun i _ => ?_) (hf.pair hg u v))
  rw [mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    ←ContinuousLinearMap.adjoint_inner_left]
  exact norm_inner_le_norm _ _

def pairing (W : Mat N) (F G : Fin N → Op N) :=
  ∑ i, ∑ j, (W i j:ℂ) • (F i*G j)

theorem pairing_right (W : Mat N) (F G : Fin N → Op N) :
    pairing W F G = ∑ i, F i*mixRows W G i := by
  simp only [pairing,mixRows,mul_sum,GibbsSymmetry.mul_scalar]

theorem pairing_left (hs : W.IsSymm) (F G : Fin N → Op N) :
    pairing W F G = ∑ i, mixRows W F i * G i := by
  simp only [pairing,mixRows,sum_mul,GibbsSymmetry.scalar_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs.apply i j]

theorem ad_pairing (T : Op N) (W : Mat N) (F G : Fin N → Op N) :
    ad T (pairing W F G) =
      pairing W (fun i => ad T (F i)) G + pairing W F (fun i => ad T (G i)) := by
  simp only [pairing,map_sum,map_smul,ad_mul,smul_add,sum_add_distrib]

theorem ad_star (h : star T = T) (U : Op N) : star (ad T U) = -ad T (star U) := by
  rw [ad_eq,star_sub (T*U) (U*T),star_mul T U,star_mul U T,h,ad_eq,neg_sub]

theorem form_right (hf : ArrayBound W (fun i => star (F i)) a) (hb : Axis B) :
    FormBound W (pairing W F (site B)) a := by
  rw [pairing_right]
  exact (form_products hf (field_array W hb)).mono (le_of_eq (mul_one _))

theorem form_left (hs : W.IsSymm) (ha : Axis A) (hg : ArrayBound W G b) :
    FormBound W (pairing W (site A) G) b := by
  rw [pairing_left hs]
  have hf : ArrayBound W (fun i => star (mixRows W (site A) i)) 1 := by
    change ArrayBound W (fun i => star (row A (W i))) 1
    simp_rw [ha.row_star]
    exact field_array W ha
  exact (form_products hf hg).mono (le_of_eq (one_mul _))

theorem form_mixed (hw : Profile W) (hf : ArrayBound W (fun i => star (F i)) a)
    (hg : ArrayBound W G b) : FormBound W (pairing W F G) (a*(2*b)) := by
  rw [pairing_right]
  exact form_products hf (hg.mix hw)

end Squeezing.WeightedTorque
