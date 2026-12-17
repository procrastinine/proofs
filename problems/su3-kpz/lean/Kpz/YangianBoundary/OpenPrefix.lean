import Kpz.YangianBoundary.EdgePair

/-!
# Prefixes of the open system

If the last few sites are removed all earlier densities agree exactly.
Once a prefix contains the interaction range, the left end observable
also stabilizes as a matrix, up to identity factors.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic Kpz.Experiment

variable {N d L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) (μ : ℝ)

variable {M : ℕ} [NeZero L] [NeZero M]

def openTerms (x : Flows) (i : Fin L) := Plan.density Q v μ ordinaryPlan x 1 i

lemma open_sum (L : ℕ) [NeZero L] (x : Flows) :
    ∑ i : Fin L, openTerms Q v μ x i = openH Q v μ L x :=
  Plan.total Q v μ ordinary_spacing x

lemma open_range (L : ℕ) [NeZero L] (x : Flows) {T : ℝ} (hm : |μ| ≤ T) :
    FiniteRange (openTerms Q v μ x (L:=L)) (Plan.depth 1 x+1) (Plan.ceiling Q v T 0 x 1) := by
  refine (Plan.finite Q v μ ordinary_spacing (ordinary_values 0) x).widen le_rfl ?_
  unfold Plan.ceiling
  exact add_le_add_left (mul_le_mul_of_nonneg_right (hm.trans (le_abs_self _)) (norm_nonneg _)) _

lemma initial_pad (h : L ≤ M) (x : Flows) :
    interaction Q (initial h) x = padL d 0 M 0 L (interaction Q (plain L) x) :=
  rename_interaction Q (Fin.castLEEmb h) (padStar (by omega : 0+L ≤ M) 0)
    (fun i A => padL_loc (by omega : 0+L ≤ M) 0 i _ (by simp) A) (plain L) x

lemma open_prefix (h : L ≤ M) (x : Flows) :
    ∑ i, FiniteRange.retain (openTerms Q v μ x (L:=M)) (fun i => i.val < L) i =
      padL d 0 M 0 L (openH Q v μ L x) := by
  let f := fun i => interaction Q (Plan.segment M ordinaryPlan 0 i) x
  have es : ∑ i, FiniteRange.retain (openTerms Q v μ x (L:=M)) (fun i => i.val < L) i =
      ∑ i : Fin L, openTerms Q v μ x (Fin.castLE h i) := by
    simp only [FiniteRange.retain,← sum_filter]
    refine sum_bij' (fun i hi => ⟨i.val,(mem_filter.mp hi).2⟩)
      (fun i _ => Fin.castLE h i) (fun _ _ => mem_univ _) (fun i _ => ?_)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    exact mem_filter.mpr ⟨mem_univ _,i.isLt⟩
  have eg : ∑ i : Fin L, Plan.gain Q ordinaryPlan x 0 (Fin.castLE h i) =
      ∑ j ∈ Finset.range L, (f (j+1)-f j) :=
    Fin.sum_univ_eq_sum_range (fun j => f (j+1)-f j) L
  have ep (i : Fin L) : padL d 0 M 0 L (loc i (V.act v)) = loc (Fin.castLE h i) (V.act v) :=
    padL_loc (by omega : 0+L ≤ M) 0 i _ (by simp) _
  rw [es]
  simp only [openTerms,Plan.density,Plan.gain_eq Q ordinary_spacing,Finset.sum_add_distrib,
    ← Finset.smul_sum,eg,Finset.sum_range_sub]
  unfold f
  rw [Plan.segment_empty,interaction_nil,sub_zero,← rename_plain h,initial_pad,
    openH,field,charge,map_add]
  simp only [← Complex.coe_smul,map_smul,map_sum,ep]

lemma face_shift (h : L ≤ M) {x : Flows} (hx : width x < L) (A : One d) :
    face Q M x A = padL d 0 M 0 L (face Q L x A) := by
  have hd := plain_sites M
  rw [plain_cut h] at hd
  have hw : width (lower x) ≤ ordinary (initial h) := by
    unfold initial
    erw [renamed_count,plain_count]
    exact (width_lower x).trans (by omega)
  have he := (probe_free Q hd hw A).eq
  rw [Matrix.sub_mul,Matrix.mul_sub,← plain_cut h,initial_pad] at he
  have ev : padL d 0 M 0 L (loc 0 A) = loc 0 A := padL_loc (by omega : 0+L ≤ M) 0 0 _ (by simp) _
  simp only [face,endpoint,adM,LinearMap.sub_apply,LinearMap.mulLeft_apply,LinearMap.mulRight_apply,
    ← Complex.coe_smul,map_add,map_sub,map_smul,padL_mul (by omega : 0+L ≤ M),ev]
  congr 2
  linear_combination (norm := abel) -he

lemma face_before {x : Flows} (hx : width x < L) (A : One d) :
    Before (width x+1) (face Q L x A) := by
  rw [face_shift Q (show width x+1 ≤ L by omega) (by omega)]
  simpa only [zero_add] using pad_before (o:=0) (n:=L) (face Q (width x+1) x A)

lemma face_norm {x : Flows} (hx : width x < L) (A : One d) :
    ‖face Q L x A‖ ≤ ‖face Q (width x+1) x A‖ := by
  rw [face_shift Q (show width x+1 ≤ L by omega) (by omega)]
  exact norm_padL_le (by omega) ..

end Kpz.Yangian.BoundaryRow
