module

public import Squeezing.DiffuseTorque

@[expose] public section

/-!
# Moving each local field to the right in the torque commutator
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

def doubleError (T : Mat N) (A : Op N) :=
  ∑ ij : Fin N × Fin N, (T ij.1 ij.2:ℂ) • ad (site X ij.1) (ad A (site Z ij.2))

def responseField (D : Single) (A : Op N) (F : Fin N → Op N) :=
  ∑ i, ad A (site D i) * F i

theorem commute_shift (D : Single) (c : ℝ) (i : Fin N) (A : Op N) :
    shifted D c i * A = A * shifted D c i + ad (site D i) A := by
  rw [shifted,ad_eq,sub_mul,mul_sub,scalar_mul,mul_scalar,one_mul,mul_one]
  abel

theorem reorder (hb : T.IsSymm) (A : Op N) (p : ℝ) :
    ad A (remainder T p) =
      responseField X A (fun i => row Z (T i)) +
      responseField Z A (fun i => field X (p/2) (T i)) +
      doubleError T A := by
  have he (i : Fin N) :
      shifted X (p/2) i * ad A (row Z (T i)) =
        (∑ j, (T i j:ℂ) • (ad A (site Z j) * shifted X (p/2) i)) +
        ∑ j, (T i j:ℂ) • ad (site X i) (ad A (site Z j)) := by
    simp only [row,map_sum,map_smul,Finset.mul_sum,mul_scalar,commute_shift,smul_add,
      Finset.sum_add_distrib]
  rw [remainder,map_sum,doubleError,Fintype.sum_prod_type]
  simp only [ad_mul,ad_shifted,he,Finset.sum_add_distrib,←add_assoc]
  unfold responseField
  congr 2
  rw [Finset.sum_comm]
  simp only [field,Finset.mul_sum,mul_scalar]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hb.apply i j]

theorem probe_shift (A : Op N) (D : Single) (i : Fin N) :
    ‖ad A (site D i)‖ ≤ ‖ad (localOp D i) A‖ := by
  rw [skew (localOp _ _),norm_neg]
  exact ad_site _ _ _

theorem pair_shift (A : Op N) (i j : Fin N) :
    ‖ad (site X i) (ad A (site Z j))‖ ≤ ‖ad (localOp X i) (ad (localOp Z j) A)‖ := by
  rw [site,site,ad_scale,map_smul,map_smul,skew A (localOp Z j),map_neg,
    norm_smul,norm_smul,norm_neg]
  have hp : ‖(1/2:ℂ)‖ ≤ 1 := by norm_num
  exact (mul_le_of_le_one_left (by positivity) hp).trans
    (mul_le_of_le_one_left (norm_nonneg _) hp)

theorem responseField_norm (h : H.toLinearMap.IsSymmetric) (hp : 0 ≤ p) (hu : p ≤ 1)
    (b : Bool) (F : Fin N → Op N) (t : ℝ) (i : Index N) :
    amplitude H p t (responseField (direction b) (back H (probe i) t) F) ≤
      ∑ j, response H (-t) i (key b j)*amplitude H p t (F j) := by
  refine (amp_sum hp hu H t _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact (amp_mul h hp hu t _ _).trans (mul_le_mul_of_nonneg_right
    (probe_shift _ (direction b) j) (amp_pos _ _ _ _))

theorem field_len (h : H.toLinearMap.IsSymmetric) (a : Expansion H k J R)
    (hp : 0 ≤ p) (hu : p ≤ 1) (b : Bool) (F : Fin N → Op N) (t : ℝ) :
    len (fun i => amplitude H p t (responseField (direction b) (back H (probe i) t) F)) ≤
      bound k J t * len (fun j => amplitude H p t (F j)) := by
  have hr := (response_schur h a (-t)).submatrix Function.injective_id (key_inj N b)
  rw [show bound k J t = bound k J (-t) by rw [bound,bound,abs_neg]]
  exact (len_upper (fun _ => amp_pos _ _ _ _) (responseField_norm h hp hu b F t)).trans
    (hr.estimate _)

theorem double_len (h : H.toLinearMap.IsSymmetric) (a : Expansion H k J R)
    (hp : 0 ≤ p) (hu : p ≤ 1) (T : Mat N) (t : ℝ) :
    len (fun i => amplitude H p t (doubleError T (back H (probe i) t))) ≤
      2 * bound k J t * radius T := by
  let w (ij : Fin N × Fin N) := |T ij.1 ij.2|
  have he : len w = radius T := by
    apply (sq_eq_sq₀ (len_pos _) (radius_pos _)).mp
    rw [radius,Real.sq_sqrt (frob_nonneg _),len_sq,Fintype.sum_prod_type]
    simp only [frob,w,sq_abs]
  rw [←he,show bound k J t = bound k J (-t) by rw [bound,bound,abs_neg]]
  apply (second_schur h a (-t)).control
  intro i
  rw [abs_of_nonneg (amp_pos _ _ _ _),doubleError]
  refine (amp_bound h hp hu t _).trans ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun ij _ => ?_))
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (pair_shift _ _ _) (abs_nonneg _)

end Squeezing.DiffuseSpin
