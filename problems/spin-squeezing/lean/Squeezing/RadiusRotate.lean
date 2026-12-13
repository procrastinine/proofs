module

public import Squeezing.RadiusWindows
public import Squeezing.WeightedTorqueLocal

@[expose] public section

/-!
# Commuting spin fields with weighted excitation counts
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

open Complex (I)
open WeightedTorque (ad_sum_left ad_scale_left ad_disjoint)

variable {J : Mat N} {R S' R' : Single} {z w : ℂ}

theorem ad_occ_site (S : Single) (i j : Fin N) :
    ad (occ i) (site S j) = -ad (site X i) (site S j) := by
  simp only [occ,ad_eq,sub_mul,mul_sub,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,
    one_mul,mul_one]
  abel

theorem ad_count_site (J : Mat N) (S : Single) (k i : Fin N) :
    ad (count J k) (site S i) = (J k i:ℂ) • (-ad (jx N) (site S i)) := by
  simp only [count,nrow,ad_sum_left,ad_scale_left,ad_occ_site,
    x_halfSpin,site_sum]
  rw [Finset.sum_eq_single i,Finset.sum_eq_single i]
  · intro j _ hj; exact ad_disjoint _ _ hj
  · simp
  · intro j _ hj
    rw [ad_disjoint _ _ hj,neg_zero]
    module
  · simp

theorem count_id (i : Fin N) : count (1:Mat N) i = occ i := by
  simp only [count,nrow,Matrix.one_apply,apply_ite Complex.ofReal,Complex.ofReal_one,
    Complex.ofReal_zero]
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl,one_smul]
  · intro j _ hj
    rw [ite_eq_right hj.symm]
    module
  · simp

theorem ad_count_x (A J : Mat N) (k i : Fin N) :
    ad (count J k) (field A X i) = 0 := by
  have h (j : Fin N) : ad (jx N) (site X j) = 0 := (site_relations j).xx
  simp only [field,row,map_sum,map_smul,ad_count_site,h,neg_zero,Sharp.op_scale_zero,
    Finset.sum_const_zero]

/-- Infinitesimal rotation about the initial polarization. -/
structure Turn (S R : Single) (z : ℂ) : Prop where
  input : S = Y ∨ S = Z
  output : R = Y ∨ R = Z
  step : ∀ {n : ℕ} (i : Fin n), -ad (jx n) (site S i) = z • site R i
  next : ∀ {n : ℕ} (i : Fin n), -ad (jx n) (site R i) = (-z) • site S i
  phase : z = I ∨ z = -I

theorem turn_y : Turn Y Z (-I) := by
  refine ⟨Or.inl rfl,Or.inr rfl,?_,?_,Or.inr rfl⟩
  · intro n i
    rw [ad_eq,(site_relations i).xy,scale_neg]
  · intro n i
    rw [ad_eq,(site_relations i).xz,neg_neg,neg_neg]

theorem Turn.flip (h : Turn S R z) : Turn R S (-z) := by
  refine ⟨h.output,h.input,h.next,?_,?_⟩
  · intro n i
    rw [neg_neg,h.step]
  · rcases h.phase with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg _)

theorem turn_z : Turn Z Y I := by simpa only [neg_neg] using turn_y.flip

theorem Turn.axis (h : Turn S R z) : Axis S := Or.inr h.input

theorem Turn.action (h : Turn S R z) (A J : Mat N) (k i : Fin N) :
    ad (count J k) (field A S i) = z • field (cut A J k) R i := by
  simp only [field,row,map_sum,map_smul,ad_count_site,h.step,cut,Matrix.of_apply,
    Complex.ofReal_mul,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => by module

theorem Turn.twice (h : Turn S R z) (A J : Mat N) (k i : Fin N) :
    ad (count J k) (ad (count J k) (field A S i)) =
      field (cut (cut A J k) J k) S i := by
  rw [h.action,map_smul,h.flip.action,smul_smul]
  have h1 : z * -z = 1 := by
    rcases h.phase with rfl | rfl <;> simp [Complex.I_mul_I]
  rw [h1,one_smul]

theorem Turn.sign (h : Turn S R z) (g : Turn S' R' w) :
    ∃ a : ℝ, |a| = 1 ∧ z*w = (a:ℂ) := by
  rcases h.phase with rfl | rfl <;> rcases g.phase with rfl | rfl
  · exact ⟨-1,by norm_num,by simp [Complex.I_mul_I]⟩
  · exact ⟨1,by norm_num,by simp [Complex.I_mul_I]⟩
  · exact ⟨1,by norm_num,by simp [Complex.I_mul_I]⟩
  · exact ⟨-1,by norm_num,by simp [Complex.I_mul_I]⟩

def doubleAd (J : Mat N) : Op N →ₗ[ℂ] Op N :=
  ∑ k, (ad (count J k)).comp (ad (count J k))

theorem doubleAd_eval (J : Mat N) (U : Op N) :
    doubleAd J U = ∑ k, ad (count J k) (ad (count J k) U) := by
  simp only [doubleAd,LinearMap.sum_apply,LinearMap.comp_apply]

theorem doubleAd_one (J : Mat N) : doubleAd J 1 = 0 := by
  simp only [doubleAd_eval,ad_eq,mul_one,one_mul,sub_self,mul_zero,zero_mul,
    Finset.sum_const_zero]

theorem doubleAd_x (A B J : Mat N) :
    doubleAd J (pair B (field A X) (field A X)) = 0 := by
  simp only [doubleAd_eval,pair,map_sum,map_smul,ad_mul,ad_count_x,zero_mul,mul_zero,
    add_zero,Sharp.op_scale_zero,Finset.sum_const_zero,map_zero]


theorem ad_twice_mul (P U V : Op N) : ad P (ad P (U*V)) =
    ad P (ad P U) * V + U * ad P (ad P V) + (2:ℂ) • (ad P U * ad P V) := by
  rw [ad_mul,map_add,ad_mul,ad_mul]
  module

theorem doubleAd_fields (h : Turn S R z) (g : Turn S' R' w)
    {a : ℝ} (ha : z*w = (a:ℂ)) (A J : Mat N) (i j : Fin N) :
    doubleAd J (field A S i * field A S' j) =
      field (cuts A J) S i * field A S' j + field A S i * field (cuts A J) S' j +
      ((2*a:ℝ):ℂ) • ∑ k, field (cut A J k) R i * field (cut A J k) R' j := by
  rw [doubleAd_eval,←cut_sum,←cut_sum]
  simp only [ad_twice_mul,h.twice,g.twice,
    Finset.sum_mul,Finset.mul_sum,Finset.smul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h.action,g.action,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,smul_smul z w,ha]
  push_cast
  module

theorem doubleAd_pair (h : Turn S R z) (g : Turn S' R' w)
    {a : ℝ} (ha : z*w = (a:ℂ)) (A B J : Mat N) :
    doubleAd J (pair B (field A S) (field A S')) =
      pair B (field (cuts A J) S) (field A S') +
      pair B (field A S) (field (cuts A J) S') +
      ((2*a:ℝ):ℂ) • ∑ k, pair B (field (cut A J k) R) (field (cut A J k) R') := by
  simp only [pair,map_sum,map_smul,doubleAd_fields h g ha]
  conv_rhs =>
    enter [2,2]
    rw [Finset.sum_comm]
    enter [2,k]
    rw [Finset.sum_comm]
  simp only [Finset.smul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [←Finset.smul_sum,←Finset.smul_sum,←Finset.smul_sum]
  module

end Squeezing.Radius
