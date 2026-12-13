module

public import Squeezing.DiffuseInterpolation

@[expose] public section

/-!
# The local response to the longitudinal field
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open GraphEnergy SpinTraces HybridCasimir OAT TowerIdentity Velocity GuardHilbert Conjecture
open Ward hiding ad
variable {H A : Op N} {k : ℕ} {J R t : ℝ}
open MixedNoise GraphEnergy.Thermal
variable {B : Op N}
open Parity HybridProduct GraphCost
variable {K : Op N} {T : Mat N} {L : ℝ}

open GibbsSymmetry
open Complex (I)

theorem left_leibniz (A B C : Op N) : ad (A*B) C = A*ad B C + ad A C*B := by
  simp only [ad_eq,mul_sub,sub_mul,mul_assoc]
  abel

theorem deform_split (hb : T.IsSymm) (A : Op N) :
    torque (deformation T) A = ((1/2:ℝ):ℂ) •
      ∑ i, (row Z (T i)*torque (site Z i) A + torque (site Z i) A * row Z (T i)) := by
  have he : ad (component Z T) A =
      ∑ i, (row Z (T i)*ad (site Z i) A + ad (site Z i) A*row Z (T i)) := by
    simp only [component,ad_left_sum,ad_scale,left_leibniz,smul_add,Finset.sum_add_distrib,
      row,Finset.sum_mul,Finset.mul_sum,scalar_mul,mul_scalar]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hb.apply i j]
  change I • ad (deformation T) A = _
  rw [deformation,ad_scale,he,smul_comm]
  simp only [torque,scalar_mul,mul_scalar,Finset.smul_sum,smul_add]
  rfl

theorem signal_cross (h : H.toLinearMap.IsSymmetric) (hp : 0 ≤ p) (hu : p ≤ 1)
    (ha : star A = A) (B : Op N) (t : ℝ) :
    |signal H p t (A*B)| ≤ amplitude H p t A * amplitude H p t B := by
  have he := prepared_inner (A:=translate H A t) (B:=translate H B t)
    (product_density N hp hu).positive
  rw [←translate_star,ha,←translate_mul h] at he
  exact he

theorem field_pair (h : H.toLinearMap.IsSymmetric) (hp : 0 ≤ p) (hu : p ≤ 1)
    (ha : A.toLinearMap.IsSymmetric) (t : ℝ) (w : Fin N → ℝ) (i : Fin N) :
    |signal H p t (row Z w*torque (site Z i) A + torque (site Z i) A * row Z w)| ≤
      2 * (‖ad (site Z i) A‖ * amplitude H p t (row Z w)) := by
  have hz : (site Z i).toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (z_axis.site_star _)
  let B := torque (site Z i) A
  have hs : star B = B := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (torque_symmetric hz ha)
  have he : amplitude H p t B ≤ ‖ad (site Z i) A‖ := by
    refine (amp_bound h hp hu t _).trans_eq ?_
    rw [show B = I • ad (site Z i) A from rfl,norm_smul,Complex.norm_I,one_mul]
  rw [signal_add,two_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [mul_comm ‖_‖]
    exact (signal_cross h hp hu (z_axis.row_star w) B t).trans
      (mul_le_mul_of_nonneg_left he (amp_pos _ _ _ _))
  exact (signal_cross h hp hu hs _ t).trans
    (mul_le_mul_of_nonneg_right he (amp_pos _ _ _ _))

theorem deform_signal (h : H.toLinearMap.IsSymmetric) (hp : 0 ≤ p) (hu : p ≤ 1)
    (hb : T.IsSymm) (ha : A.toLinearMap.IsSymmetric) (t : ℝ) :
    |signal H p t (torque (deformation T) A)| ≤
      ∑ i, ‖ad (site Z i) A‖ * amplitude H p t (row Z (T i)) := by
  rw [deform_split hb,signal_scale,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    signal_sum]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => field_pair h hp hu ha t (T i) i))
    (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
  rw [←Finset.mul_sum]
  ring

theorem site_meeting (K : Op N) (t : ℝ) (i j : Fin N) :
    ‖ad (site Z j) (translate K (site X i) t)‖ ≤ response K t (key true i) (key false j) := by
  rw [response,key_x,key_z,site,site,translate_smul,ad_scale,map_smul,norm_smul,norm_smul]
  have he : ‖(1/2:ℂ)‖ ≤ 1 := by norm_num
  exact (mul_le_of_le_one_left (by positivity) he).trans (mul_le_of_le_one_left
    (norm_nonneg _) he)

theorem drift_bound (hk : Rotational K) (hb : T.IsSymm) (a : Expansion K k J R)
    (hp : 0 ≤ p) (hu : p ≤ 1) (t s : ℝ) :
    len (drift K T p t s) ≤ bound k J (t-s) *
      len (fun j => amplitude (system K T) p s (row Z (T j))) := by
  apply ((response_schur hk.symmetric a (t-s)).submatrix
    (key_inj N true) (key_inj N false)).control
  intro i
  have hx : (site X i).toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (x_axis.site_star _)
  refine (deform_signal (system_symmetric hk T) hp hu hb (translate_symmetric hx) s).trans ?_
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (site_meeting _ _ _ _) (amp_pos _ _ _ _)

end Squeezing.DiffuseSpin
