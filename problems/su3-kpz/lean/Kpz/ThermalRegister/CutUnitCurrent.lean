import Kpz.ThermalRegister.CutSourceLimit
import Kpz.ThermalRegister.CutImagCharge

/-!
# Physical observations at the initial cut

The trivial register leaves all physical observables in their original
coordinates. In this representation the finite averaged current has
zero leakage on both sides, and its truncations have operator-norm
errors uniform in the enclosing interval.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

open Filter
open scoped Topology

variable [NeZero d] (η : Bond d) (β : ℝ) (J : Obs d 2) {w : ℝ → ℂ} {q : ℝ} {r : ℕ}

def sourceSize (w : ℝ → ℂ) :=
  sourcePrice η β J 2 + ‖sourceMatrix η β J w 1‖

lemma sourceSize_nonneg (w : ℝ → ℂ) : 0 ≤ sourceSize η β J w :=
  add_nonneg (sourcePrice_nonneg _ _ _ (by norm_num)) (norm_nonneg _)

lemma source_test (hw : UnitWeight w) (hr : 1 ≤ r) :
    Test r (sourceSize η β J w) (sourceBox η β J w r) := by
  refine ⟨source_support _ _ _ _ _,?_⟩
  have ht := (source_step_test η β J hw (le_refl 2) (le_refl 1) hr).bound
  rw [map_sub] at ht
  have h₁ : Test 1 ‖sourceMatrix η β J w 1‖ (sourceBox η β J w 1) :=
    test_boxVector le_rfl
  refine (norm_le_norm_sub_add _ _).trans (add_le_add (ht.trans ?_) (h₁.grow hr).bound)
  exact mul_le_of_le_one_right (sourcePrice_nonneg _ _ _ (by norm_num)) (by norm_num)

omit [NeZero d] in
lemma unit_uk (n k : ℕ) : (Gate.unitGate d).Uk k (r:=n) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Gate.Uk,ih]
    split
    · rw [Matrix.mul_one]
      exact map_one (thA _)
    · rfl

lemma physical_unit (v : Loc d) (n : ℕ) :
    physicalLeft (Gate.unitGate d) v n = siteBox Unit n v := by
  rw [physicalLeft,unit_uk,turnBy,Matrix.one_mul,conjTranspose_one,Matrix.mul_one]

lemma unit_centre (n : ℕ) : (Train.unit η).centre n = free η Unit (edges n) := by
  rw [Train.centre,Train.cut,unit_uk,turnBy,Matrix.one_mul,conjTranspose_one,Matrix.mul_one]
  exact add_zero _

lemma unit_deviation (v z : Loc d) (n : ℕ) :
    deviation ((Train.unit η).centre n) β
      (physicalLeft (Gate.unitGate d) v n - physicalLeft (Gate.unitGate d) z n) =
        deviation (chainH η n) β (inBox n 0 (v-z)) := by
  rw [unit_centre,physical_unit,physical_unit,siteBox,siteBox,← map_sub,
    free,deviation,covariance,connected,conjTranspose_siteHom,
    ← map_mul,gibbs_hom,gibbs_hom,gibbs_hom]
  rw [inBox_zero (v-z),map_sub,← inBox_zero,← inBox_zero]
  rfl

lemma unit_error (hq : 2 ≤ q) (hr : 1 ≤ r) (hn : r ≤ n+1) :
    ‖physicalLeft (Gate.unitGate d) (sourceBox η β J (fun _ => 1) r) n -
      (Train.unit η).imagAverage β n (siteHom Unit (Cfg d (edges n+1))
        (centralPair J (n+1)))‖ ≤ sourcePrice η β J q * (1/q)^r := by
  rw [physical_unit,siteBox,Train.imagAverage,unit_centre,free,
    ← imagAverage_hom,← map_sub]
  refine (norm_siteHom _ _).trans ?_
  rw [norm_sub_rev]
  have h := source_error_at η β J UnitWeight.one hq hr hn
  rwa [sourceMatrix,weightedMean_one] at h

lemma unit_orthogonal {η : Bond d} {v : One d} (hc : η.Conserves v) (b : Bool) (n : ℕ) :
    (Train.unit η).TestBound β b
      ((Train.unit η).imagAverage β n (siteHom Unit (Cfg d (edges n+1))
        (centralPair (η.jcur2 v) (n+1)))) 0 := by
  intro B hB
  rw [Train.imagAverage,unit_centre,centralPair,Block.current_at_center hc,
    hB.orthogonal_current β hc,norm_zero,zero_mul]

lemma unit_half {η : Bond d} {v : One d} (hc : η.Conserves v) (hq : 2 ≤ q)
    (hr : 1 ≤ r) (hn : r ≤ n+1) (b : Bool) :
    (Train.unit η).TestBound β b
      (physicalLeft (Gate.unitGate d) (sourceBox η β (η.jcur2 v) (fun _ => 1) r) n)
      (sourcePrice η β (η.jcur2 v) q * (1/q)^r) := by
  intro B hB
  have hz := unit_orthogonal β hc b n B hB
  rw [zero_mul,norm_le_zero_iff] at hz
  rw [← sub_zero (gibbs _ _ _),← hz,← gibbs_sub,← Matrix.mul_sub,mul_comm _ ((Train.unit η).rms β n B)]
  exact ((Train.unit η).rms_pair β n _ _).trans (mul_le_mul_of_nonneg_left
    (((Train.unit η).rms_le β n _).trans (unit_error η β (η.jcur2 v) hq hr hn))
    ((Train.unit η).rms_nonneg _ _ _))

end Auxiliary
end Kpz.ThermalTransport
