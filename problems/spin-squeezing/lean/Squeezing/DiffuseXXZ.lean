module

public import Squeezing.DiffuseThreshold
public import Squeezing.GraphEnergyMeanGibbs

@[expose] public section

/-!
# Nonuniform XXZ exchange with no perturbative restriction on the exchange ratio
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

open GraphDynamics
open Complex (I)
variable {P : Mat N} {Jz : ℝ}

theorem dot_commute {U V W A B C D E F : Op N} (h : GraphSpin.Vector U V W A B C)
    (h' : GraphSpin.Vector U V W D E F) : ad U (A*D+B*E+C*F) = 0 := by
  rw [map_add,map_add,ad_mul,ad_mul,ad_mul]
  simp only [ad_eq,h.xx,h'.xx,h.xy,h'.xy,h.xz,h'.xz,zero_mul,mul_zero,
    neg_mul (I • B) F,mul_neg C (I • E),GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar]
  abel

theorem iso_commute (P : Mat N) (U : Op N)
    (h : ∀ i j : Fin N,
      ad U (site X i*site X j + site Y i*site Y j + site Z i*site Z j) = 0) :
    Commute (V P P P) U := by
  apply Commute.symm
  apply sub_eq_zero.mp
  change ad U (V P P P) = 0
  simp only [V,component,←Finset.sum_add_distrib,map_sum]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have he := h i j
  rw [map_add,map_add] at he
  rw [map_add,map_add,map_smul,map_smul,map_smul]
  rw [eq_neg_of_add_eq_zero_right he]
  module

theorem isotropic (P : Mat N) : Rotational (V P P P) := by
  refine ⟨V_symmetric _ _ _,iso_commute P _ ?_,iso_commute P _ ?_,V_charge _ _⟩
  · exact fun i j => dot_commute (site_relations i) (site_relations j)
  intro i j
  rw [add_assoc,add_comm (site X i*site X j)]
  exact dot_commute (site_relations i).cycle (site_relations j).cycle

def iso (P : Mat N) (J : ℝ) := ((-J/2:ℝ):ℂ) • V P P P

theorem iso_rot (P : Mat N) (J : ℝ) : Rotational (iso P J) := (isotropic P).scalar _

theorem regular_bonds (hr : Regular P 0) (d : ℝ) : Bonds (d • P) |d| := by
  refine ⟨hr.symm.smul _,by simp [hr.hollow],abs_nonneg _,fun i => ?_⟩
  simp only [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (hr.nonneg le_rfl i _),
    ←Finset.mul_sum,hr.rows,mul_one,le_refl]

theorem iso_expansion (hr : Regular P 0) (J : ℝ) :
    Expansion (iso P J) 2 (2*|J|) (2*|J| *N) := by
  have hb : Bonds P 1 := by simpa using regular_bonds hr 1
  have ht := (((component_expansion hb x_axis).add (component_expansion hb y_axis)).add
    (component_expansion hb z_axis)).smul ((-J/2:ℝ):ℂ)
  refine ht.grow le_rfl ?_ ?_
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_nonneg J]
  rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [mul_nonneg (abs_nonneg J) (Nat.cast_nonneg (α:=ℝ) N)]

theorem xxz_system (P : Mat N) (K : Op N) (J Jz : ℝ) :
    xxz K J Jz P = system (K + iso P J) ((J-Jz) • P) := by
  rw [xxz,iso,system,deformation,V,V,component_scale,component_scale,component_scale,
    component_scale]
  push_cast
  module

theorem ferro_system (P : Mat N) (J Jz : ℝ) :
    xxz 0 J Jz P = system (iso P J) ((J-Jz) • P) := by rw [xxz_system,zero_add]

theorem deviation_regular (hr : Regular P 0) (d : ℝ) :
    deviation (d • P) d = |d| * Real.sqrt (frob P) := by
  have he : defect (d • P) d = 0 := by
    ext i
    simp [defect,←Finset.mul_sum,hr.rows]
  rw [deviation,he,radius,frob_scale,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  have hz : len (0 : Fin N → ℝ) = 0 := norm_zero
  rw [hz,add_zero]

def xxzError (P : Mat N) (J Jz t : ℝ) :=
  error 2 (2*|J|) |J-Jz| ((J-Jz) • P) (J-Jz) t

theorem xxz_estimate (hn : 2 ≤ N) (hr : Regular P 0) (hp : 0 ≤ p) (hu : p ≤ 1)
    (J Jz t : ℝ) :
    Estimate (output (xxz 0 J Jz P) p t) p (shear p (J-Jz) t) (xxzError P J Jz t) := by
  rw [ferro_system]
  exact estimate hn (iso_rot P J) (regular_bonds hr _) (iso_expansion hr _) hp hu _ _

end Squeezing.DiffuseSpin
