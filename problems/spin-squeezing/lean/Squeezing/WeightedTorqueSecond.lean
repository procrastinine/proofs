module

public import Squeezing.WeightedTorqueDerivative

@[expose] public section

/-!
# Second derivatives of the site spins

One more derivative of each local expression still has a bounded
spin operator on the left and an array controlled by the field
quadratic form on the right.
-/

noncomputable section
namespace Squeezing.WeightedTorque

open ChainOperators GuardHilbert GraphEnergy HybridCasimir SpinTraces OAT
open GraphDynamics TowerIdentity
open Finset
open scoped InnerProductSpace

variable {N : ℕ} {W P : Mat N} {A B C : Single} {T : Op N} {a b : ℝ}

open Sharp (bilinear)

theorem ad_pair (T U V : Op N) :
    ad T (ad U V) = ad (ad T U) V + ad U (ad T V) := by
  rw [ad_eq U,map_sub,ad_mul,ad_mul,ad_eq (ad T U),ad_eq U]
  abel

namespace Derivative

theorem bracket_cap (h : Derivative W T a) (ha : Axis A) (hb : Axis B) (i : Fin N) :
    ‖ad T (bracket A B i)‖ ≤ 2*a := by
  rw [bracket,ad_pair]
  refine (norm_add_le _ _).trans ?_
  linarith only [ad_norm (h.site_norm ha i) (hb.site_norm i),
    ad_norm (ha.site_norm i) (h.site_norm hb i)]

theorem remainder_cap (h : Derivative W T a) (ha : Axis A) (hb : Axis B)
    (hc : Axis C) (i : Fin N) : ‖ad T (remainder A B C i)‖ ≤ 4*a := by
  rw [remainder,ad_pair]
  refine (norm_add_le _ _).trans ?_
  linarith only [ad_norm (h.site_norm ha i) (bracket_norm hb hc i),
    ad_norm (ha.site_norm i) (h.bracket_cap hb hc i)]

theorem piece (h : Derivative W T a) (hw : Profile W) (ha : Axis A) (hb : Axis B)
    (hc : Axis C) :
    ArrayBound W (fun i => ad T (bracket A C i * row B (W i))) (4*a) := by
  simp_rw [ad_mul]
  have hp := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.nonneg
  exact (((field_array W hb).left hp (h.bracket_cap ha hc)).add
    ((h.row_bound hw hb).left zero_le_one (bracket_norm ha hc))).mono (by linarith)

theorem bilinear_site (h : Derivative W T a) (hw : Profile W) (ha : Axis A) (hb : Axis B)
    (hc : Axis C) :
    ArrayBound W (fun i => ad T (ad (bilinear A B W) (site C i))) (12*a) := by
  simp_rw [ad_bilinear_site hw.symm,map_add,map_smul]
  have hp := mul_nonneg (by norm_num : (0:ℝ) ≤ 4) h.nonneg
  exact (((h.piece hw ha hb hc).add (h.piece hw hb ha hc)).add
    (diag_array hw hp (h.remainder_cap ha hb hc))).mono (by linarith)

theorem cross_site (h : Derivative W T a) (hw : Profile W) (ha : Axis A) (hb : Axis B)
    (hc : Axis C) (r : ℝ) :
    ArrayBound W (fun i => ad T (ad ((r:ℂ) • Sharp.cross A B W) (site C i))) (12*|r| *a) := by
  simp_rw [Sharp.cross,ad_scale_left,ad_add_left,map_smul,map_add]
  have hh := (((h.bilinear_site hw ha hb hc).add (h.bilinear_site hw hb ha hc)).scale
    ((1/2:ℝ):ℂ)).scale (r:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at hh
  exact hh.mono (by linarith)

end Derivative

structure LocalTorque (W : Mat N) (T : Op N) (a : ℝ) : Prop extends Derivative W T a where
  hermitian : star T = T
  second : ∀ ⦃C : Single⦄, Axis C →
    ArrayBound W (fun i => ad T (ad T (site C i))) (4*a^2)

theorem cross_local (h : Profile W) (ha : Axis A) (hb : Axis B) (r : ℝ) :
    LocalTorque W ((r:ℂ) • Sharp.cross A B W) (3*|r|) := by
  have hd := cross_bound h ha hb r
  refine ⟨hd,?_,fun C hc => (hd.cross_site h ha hb hc r).mono (by linarith)⟩
  rw [star_smul (r:ℂ) (Sharp.cross A B W),Complex.star_def,Complex.conj_ofReal]
  exact congrArg (fun U : Op N => (r:ℂ) • U)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (Sharp.cross_symmetric ha hb h.symm))

end Squeezing.WeightedTorque
