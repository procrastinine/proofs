import Kpz.YangianBoundary.TwistSupport
import Kpz.YangianBoundary.Longitudinal
import Kpz.YangianEnergy.Canonical
import Kpz.YangianEnergy.Crossing
import Kpz.ThermalState.CutFunctional

/-!
# A finite-volume sum rule with two explicit boundary errors

The derivative of a spin expectation in the uniform field is a
canonical covariance. Split the spin at an interior site. The
commutator identity evaluates the part touching the near end, and
the two canonical covariances between opposite ends remain.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic Kpz.Experiment

variable {N d L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) (μ : ℝ)

omit [NeZero d] in
lemma canonical_add_spin (H A B X : Obs d L) :
    canonical H (A+B) X = canonical H A X + canonical H B X := by
  have he : strip H 1 X (A+B) = fun t => strip H 1 X A t + strip H 1 X B t := by
    funext t
    rw [strip,Matrix.mul_add,gibbs_add]
    rfl
  change kubo H 1 X (A+B) - _ = (kubo H 1 X A - _) + (kubo H 1 X B - _)
  rw [kubo,he,intervalIntegral.integral_add
    ((continuous_strip H X A 1).intervalIntegrable _ _)
    ((continuous_strip H X B 1).intervalIntegrable _ _)]
  change kubo H 1 X A + kubo H 1 X B - gibbs H 1 X * gibbs H 1 (A+B) =
    (kubo H 1 X A - gibbs H 1 X * gibbs H 1 A) + (kubo H 1 X B - gibbs H 1 X * gibbs H 1 B)
  rw [gibbs_add,mul_add]
  abel

omit [NeZero d] in
lemma canonical_spin {H W : Obs d L} (h : Commute H W) (X : Obs d L) :
    canonical H W X = connected H 1 W X := by
  have he : strip H 1 X W = fun _ => gibbs H 1 (W*X) := by
    funext t
    rw [strip,← gibbs_cycle H W _ 1 h,← gibbs_imaginary H (W*X) 1 (t*1)]
    rw [imaginary,imaginary,← Matrix.mul_assoc,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,(commute_weight H _ h).eq]
  change kubo H 1 X W - gibbs H 1 X * gibbs H 1 W = _
  rw [kubo,he,intervalIntegral.integral_const,sub_zero,one_smul,mul_comm,connected]

omit [NeZero d] in
lemma canonical_bracket (H A X : Obs d L) :
    canonical H A (spinDeriv H X) = gibbs H 1 (spinDeriv A X) := by
  change kubo H 1 (spinDeriv H X) A - gibbs H 1 (spinDeriv H X) * gibbs H 1 A = _
  rw [gibbs_spinDeriv H H X 1 (Commute.refl _),zero_mul,sub_zero,spinDeriv_swap A X,gibbs_neg]
  simpa using kubo_commutator H X A 1

omit [NeZero d] in
lemma left_segment (q : One d) (i : Fin L) : left i q = segmentSpin q 0 i.val := by
  have h : univ.filter (fun j : Fin L => 0 ≤ j.val ∧ j.val < i.val) = Iio i := by
    ext j
    simp
  rw [segmentSpin,h,left]

omit [NeZero d] in
lemma right_segment (q : One d) (i : Fin L) : right i q = segmentSpin q i.val L := by
  have h : univ.filter (fun j : Fin L => i.val ≤ j.val ∧ j.val < L) = Ici i := by
    ext j
    simp
  rw [segmentSpin,h,right]

omit [NeZero d] in
lemma charge_split (q : One d) (i : Fin L) :
    charge q = segmentSpin q 0 i.val + segmentSpin (L:=L) q i.val L := by
  rw [← segmentSpin_split q (Nat.zero_le _) i.isLt.le]
  simp [segmentSpin,charge]

variable [NeZero L] (x : Flows)

lemma open_crossing (i : Fin L) :
    gibbs (interaction Q (plain L) x) 1
      (spinDeriv (segmentSpin (V.act v) 0 i.val) (ordered V (V.act v) L)) =
    -(G.Cadj:ℂ) * gibbs (interaction Q (plain L) x) 1 (crossing (V.act v) 0 i.val L) := by
  let H := interaction Q (plain L) x
  have e := crossing_functional (insertedMean H 1 1) i v
    (fun a => insertedMean_rotation (V.T a) H 1 1 (plain_comm Q x a) (Commute.one_left _))
    (insertedMean_rotation (V.act v) H 1 1 (interaction_spin Q (plain L) x v) (Commute.one_left _))
  simpa only [H,insertedMean,LinearMap.coe_mk,AddHom.coe_mk,one_mul,left_segment,right_segment,
    crossing] using e

lemma deriv_zero_eq (L : ℕ) [NeZero L] :
    deriv (edgeCurve Q v x (V.act v) L) 0 =
      (canonical (interaction Q (plain L) x) (charge (V.act v)) (face Q L x (V.act v))).re := by
  rw [(edge_deriv Q v 0 x _ L).deriv,openH,field,neg_zero,zero_smul,zero_add,
    canonical_spin (interaction_spin Q (plain L) x v)]
  simp only [connected,gibbs_neg,neg_mul,← neg_sub',Complex.neg_re,neg_neg]

theorem ward_identity (i : Fin L) :
    let H := interaction Q (plain L) x
    let q := V.act v
    deriv (edgeCurve Q v x q L) 0 =
      -(G.Cadj/2) * (gibbs H 1 (crossing q 0 i.val L)).re +
      ((canonical H (segmentSpin q 0 i.val) (far Q L x q)).re +
        (canonical H (segmentSpin q i.val L) (face Q L x q)).re) := by
  let H := interaction Q (plain L) x
  let q := V.act v
  let S := segmentSpin (L:=L) q 0 i.val
  have he := congrArg (canonical H S) (face_diff Q v x L)
  rw [map_sub,map_smul,smul_eq_mul,canonical_bracket,open_crossing Q v x i] at he
  have hr : ((canonical H S) (face Q L x q)).re -
      ((canonical H S) (far Q L x q)).re =
      -(G.Cadj/2) * (gibbs H 1 (crossing q 0 i.val L)).re := by
    rw [← Complex.sub_re,he,← mul_assoc,show (1/2:ℂ) * -(G.Cadj:ℂ) =
      ((-(G.Cadj/2):ℝ):ℂ) by push_cast; ring,Complex.re_ofReal_mul]
  dsimp only
  rw [deriv_zero_eq,charge_split _ i,canonical_add_spin,Complex.add_re]
  exact (congrArg (· + (canonical H (segmentSpin q i.val L) (face Q L x q)).re)
    (sub_eq_iff_eq_add.mp hr)).trans (add_assoc ..)

end Kpz.Yangian.BoundaryRow
