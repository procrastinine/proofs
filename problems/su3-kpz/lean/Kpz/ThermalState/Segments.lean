import Kpz.ThermalState.Restoration
import Kpz.ThermalState.MidpointDecay

/-!
# Uniform comparison at an arbitrary cut

An interval may already have missing bonds. To pass from a suffix
starting at site `k` to the one starting at `p`, we remove at most
one more bond and integrate over the intervening sites. On a compact
temperature interval the same bounds apply at every step.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

variable (η : Bond d) (S : Finset (Fin n)) (β : ℝ)

/-- A bound for all corrections at times of magnitude at most `|T|`. -/
def correctionBound (T : ℝ) := 2 * localityFactor η T

theorem one_le_correctionBound (T : ℝ) : 1 ≤ correctionBound η T := by
  have h : 1 ≤ localityFactor η T := Real.one_le_exp (by positivity)
  unfold correctionBound
  linarith

theorem correctionBound_mono {t T : ℝ} (ht : |t| ≤ |T|) :
    correctionBound η t ≤ correctionBound η T := by
  have hk : 4 * |t| * ‖η.h‖ ≤ 4 * |T| * ‖η.h‖ := by gcongr
  unfold correctionBound localityFactor
  gcongr

/-- The bonds within a suffix starting at site `k`. -/
def fromSite (k : ℕ) := S.filter fun i => k ≤ i.val

/-- The bonds in the suffix, excluding the cut and everything to its right. -/
def untilSite (k p : ℕ) := (fromSite S k).filter fun i => i.val+1 < p

@[simp] theorem fromSite_zero : fromSite S 0 = S := by
  ext i
  simp [fromSite]

theorem cut_partition {k p : ℕ} (hk : k < p) (j : Fin n) (hj : j.succ.val = p) :
    bondEnergy η ((fromSite S k).erase j) =
      bondEnergy η (untilSite S k p) + bondEnergy η (fromSite S p) := by
  have he : (fromSite S k).erase j = untilSite S k p ∪ fromSite S p := by
    ext i
    simp only [untilSite, fromSite, mem_union, mem_erase, mem_filter, ne_eq, Fin.ext_iff]
    rw [Fin.val_succ] at hj
    constructor
    · rintro ⟨hne, hm, hi⟩
      by_cases hl : i.val+1 < p
      · exact Or.inl ⟨⟨hm, hi⟩,hl⟩
      · exact Or.inr ⟨hm, by omega⟩
    · rintro (⟨⟨hm, hi⟩,hl⟩|⟨hm,hr⟩)
      · exact ⟨by omega, hm, hi⟩
      · exact ⟨by omega, hm, by omega⟩
  have hd : Disjoint (untilSite S k p) (fromSite S p) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj'
    have h1 := (mem_filter.mp hi).2
    have h2 := (mem_filter.mp hj').2
    omega
  rw [he, bondEnergy, Finset.sum_union hd]
  rfl

theorem untilSite_before (k p : ℕ) : Before p (bondEnergy η (untilSite S k p)) := by
  intro j hj
  apply bondEnergy_nonlocal
  intro i hi
  have h := (mem_filter.mp hi).2
  omega

theorem fromSite_after (p : ℕ) : After p (bondEnergy η (fromSite S p)) := by
  intro j hj
  apply bondEnergy_nonlocal
  intro i hi
  have h := (mem_filter.mp hi).2
  omega

omit [NeZero d] in
theorem weight_split {X Y : Obs d n} (hc : Commute X Y) (t : ℝ) :
    weight (X+Y) t = weight X t * weight Y t := by
  rw [weight, weight, weight, neg_add, smul_add]
  exact Matrix.exp_add_of_commute _ _ ((hc.neg_left.neg_right.smul_left t).smul_right t)

theorem segment_cut {k p : ℕ} (hk : k < p) (j : Fin n) (hj : j.succ.val = p) :
    ThermalCut p (bondEnergy η (fromSite S k)) (bondEnergy η (untilSite S k p))
      (bondEnergy η (fromSite S p)) β
      (correction η (fromSite S k) ((fromSite S k).erase j) (β/2)) where
  full := bondEnergy_herm _ _
  left := bondEnergy_herm _ _
  right := bondEnergy_herm _ _
  before := untilSite_before _ _ _ _
  after := fromSite_after _ _ _
  factor := by
    have hc := commute_separate (untilSite_before η S k p) (fromSite_after η S p)
    rw [correction, Matrix.mul_assoc _ (weight (bondEnergy η (untilSite S k p)) _),
      ← weight_split hc, ← cut_partition η S hk j hj, Matrix.mul_assoc,
      weight_neg_mul, Matrix.mul_one]

theorem erase_agrees (j : Fin n) : ∀ i, i ≠ j → (i ∈ S ↔ i ∈ S.erase j) := by
  intro i hi
  rw [mem_erase, and_iff_right hi]

theorem controlled_erase (j : Fin n) {M : ℝ} (hm : correctionBound η β ≤ M) :
    Controlled M (correction η S (S.erase j) β) :=
  Controlled.of_inverse (lt_of_lt_of_le zero_lt_one ((one_le_correctionBound η β).trans hm))
    (correction_inverse η S _ β)
    ((correction_norm η j S _ β (erase_agrees S j)).trans hm)
    ((correction_norm η j _ S β (fun i hi => (erase_agrees S j i hi).symm)).trans hm)

theorem controlled_piece (j : Fin n) (r : ℕ) {M : ℝ} (hm : correctionBound η β ≤ M) :
    Controlled M (localCorrection η S (S.erase j) β j r) :=
  Controlled.of_inverse (lt_of_lt_of_le zero_lt_one ((one_le_correctionBound η β).trans hm))
    (localCorrection_inverse η j S _ β r)
    ((localCorrection_norm η j S _ β (erase_agrees S j) r).trans hm)
    ((localCorrection_norm η j _ S β (fun i hi => (erase_agrees S j i hi).symm) r).trans hm)

def segmentPiece (j : Fin n) (r : ℕ) :=
  localCorrection η S (S.erase j) β j (min (r-1) n)

theorem segmentPiece_error (j : Fin n) (r : ℕ) {M : ℝ} (hm : correctionBound η β ≤ M) :
    ‖segmentPiece η S β j r - correction η S (S.erase j) β‖ ≤ M * (1/2)^r := by
  have hM := (one_le_correctionBound η β).trans hm
  rw [segmentPiece]
  by_cases hr : n ≤ r-1
  · rw [min_eq_right hr, localCorrection_full, sub_self, norm_zero]
    positivity
  rw [min_eq_left (by omega : r-1 ≤ n)]
  refine (localCorrection_sub η j S _ β (erase_agrees S j) (by omega)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (by positivity))
  have hp := localityFactor_pos η β
  unfold correctionBound
  cases r with
  | zero => simp; linarith
  | succ r => rw [Nat.succ_sub_one, pow_succ]; exact le_of_eq (by ring)

def localSegmentCut {k p : ℕ} (hk : k < p) (j : Fin n) (hj : j.succ.val = p)
    {M : ℝ} (hm : correctionBound η (β/2) ≤ M) :
    LocalCut p (bondEnergy η (fromSite S k)) (bondEnergy η (fromSite S p)) β M where
  L := bondEnergy η (untilSite S k p)
  E := correction η (fromSite S k) ((fromSite S k).erase j) (β/2)
  piece := segmentPiece η (fromSite S k) (β/2) j
  cut := segment_cut η S β hk j hj
  one_le := (one_le_correctionBound η _).trans hm
  controlled := controlled_erase η _ _ _ hm
  piece_control r := controlled_piece η _ _ _ _ hm
  piece_left r := (localCorrection_after η j _ _ (β/2) _).weaken (by omega)
  piece_right r := by
    cases r with
    | zero =>
      simp only [segmentPiece, Nat.zero_sub, Nat.zero_min, localCorrection, restricted_zero,
        weight, neg_zero, smul_zero, NormedSpace.exp_zero, Matrix.one_mul]
      exact Avoid.one
    | succ r =>
      unfold segmentPiece
      exact (localCorrection_before η j _ _ (β/2) _).weaken (by omega)
  piece_error r := segmentPiece_error η _ _ _ r hm
  piece_full := by
    rw [segmentPiece, Nat.succ_sub_one, min_self, localCorrection_full]

theorem segment_cuts {M : ℝ} (hm : correctionBound η (β/2) ≤ M) :
    Cuts (fun k => bondEnergy η (fromSite S k)) β M where
  herm _ := bondEnergy_herm _ _
  cut k p hk hp := ⟨localSegmentCut η S β hk ⟨p-1, by omega⟩
    (by simp only [Fin.val_succ]; omega) hm⟩

end Kpz.ThermalState
