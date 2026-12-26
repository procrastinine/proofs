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

theorem untilSite_after (k p : ℕ) : After k (bondEnergy η (untilSite S k p)) := by
  intro j hj
  apply bondEnergy_nonlocal
  intro i hi
  have h := (mem_filter.mp (mem_filter.mp hi).1).2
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

/-! ### A field that the interaction conserves -/

/-- The field `f` on the sites from `a` to `b-1`. -/
def fieldSites (f : One d) (n a b : ℕ) : Obs d (n+1) :=
  ∑ i ∈ univ.filter (fun i : Fin (n+1) => a ≤ i.val ∧ i.val < b), loc i f

omit [NeZero d] in
theorem fieldSites_herm {f : One d} (hf : fᴴ = f) (n a b : ℕ) :
    (fieldSites f n a b)ᴴ = fieldSites f n a b := by
  rw [fieldSites, conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [conjTranspose_loc, hf]

omit [NeZero d] in
@[simp] theorem fieldSites_zero (n a b : ℕ) : fieldSites (0 : One d) n a b = 0 := by
  rw [fieldSites]
  exact Finset.sum_eq_zero fun i _ => loc_zero i

omit [NeZero d] in
theorem fieldSites_full (f : One d) (n : ℕ) : fieldSites f n 0 (n+1) = ∑ i : Fin (n+1), loc i f := by
  rw [fieldSites]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, iff_true]
  omega

omit [NeZero d] in
theorem fieldSites_add (f : One d) {n a b c : ℕ} (h₁ : a ≤ c) (h₂ : c ≤ b) :
    fieldSites f n a b = fieldSites f n a c + fieldSites f n c b := by
  rw [fieldSites, fieldSites, fieldSites, ← Finset.sum_union]
  · congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_union]
    omega
  · refine Finset.disjoint_left.mpr fun i hi hj => ?_
    have h₃ := (mem_filter.mp hi).2
    have h₄ := (mem_filter.mp hj).2
    omega

omit [NeZero d] in
theorem fieldSites_before (f : One d) (n a b : ℕ) : Before b (fieldSites f n a b) := by
  intro j hj
  refine (siteMU j).comm_sum _ fun i hi => comm_loc_of_ne ?_ f
  have h := (mem_filter.mp hi).2
  rintro rfl
  omega

omit [NeZero d] in
theorem fieldSites_after (f : One d) (n a b : ℕ) : After a (fieldSites f n a b) := by
  intro j hj
  refine (siteMU j).comm_sum _ fun i hi => comm_loc_of_ne ?_ f
  have h := (mem_filter.mp hi).2
  rintro rfl
  omega

variable {f : One d}

/-- The field commutes with every bond between two of its sites. -/
theorem bond_field (hf : η.Conserves f) (j : Fin n) {a b : ℕ} (ha : a ≤ j.val) (hb : j.val+1 < b) :
    Commute (η.bondF 0 (n+1) j.val) (fieldSites f n a b) := by
  have h₁ := η.bondF_comm_total hf 0 (n+1) j.val
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun i : Fin (n+1) => a ≤ i.val ∧ i.val < b)] at h₁
  have h₂ : Commute (η.bondF 0 (n+1) j.val)
      (∑ i ∈ univ.filter (fun i : Fin (n+1) => ¬(a ≤ i.val ∧ i.val < b)), loc i f) := by
    refine Commute.sum_right _ _ _ fun i hi => ?_
    have h := (mem_filter.mp hi).2
    refine η.bondF_comm_of (by omega) (comm_loc_of_ne ?_ f) (comm_loc_of_ne ?_ f)
    · rintro rfl
      exact h ⟨by simpa using ha, by simp only [sub_zero, Int.toNat_natCast]; omega⟩
    · rintro rfl
      exact h ⟨by simp only [sub_zero, Int.toNat_natCast]; omega, by simpa using hb⟩
  have h₃ := h₁.sub_right h₂
  rw [add_sub_cancel_right] at h₃
  exact h₃

theorem energy_field (hf : η.Conserves f) {a b : ℕ} (hS : ∀ j ∈ S, a ≤ j.val ∧ j.val+1 < b) :
    Commute (bondEnergy η S) (fieldSites f n a b) :=
  Commute.sum_left _ _ _ fun j hj => bond_field η hf j (hS j hj).1 (hS j hj).2

/-- The exponent of the Gibbs weight for the bonds in `S` at inverse temperature `β` and the field `f`
on the sites from `a` to `b-1`. The weight itself is taken at temperature one. -/
def polarized (f : One d) (a b : ℕ) : Obs d (n+1) := β • bondEnergy η S - fieldSites f n a b

theorem polarized_herm (hf : fᴴ = f) (a b : ℕ) :
    (polarized η S β f a b)ᴴ = polarized η S β f a b := by
  rw [polarized, conjTranspose_sub, conjTranspose_smul, star_trivial, bondEnergy_herm, fieldSites_herm hf]

omit [NeZero d] in
theorem weight_scale (X : Obs d n) (β t : ℝ) : weight (β • X) t = weight X (β*t) := by
  rw [weight, weight, ← smul_neg, smul_smul, mul_comm]

/-- The field does not change the ratio of the weights for two sets of bonds. -/
theorem polarized_ratio (hf : η.Conserves f) {a b : ℕ} {S T : Finset (Fin n)}
    (hS : ∀ j ∈ S, a ≤ j.val ∧ j.val+1 < b) (hT : ∀ j ∈ T, a ≤ j.val ∧ j.val+1 < b) (t : ℝ) :
    weight (polarized η S β f a b) t = correction η S T (β*t) * weight (polarized η T β f a b) t := by
  have h (U : Finset (Fin n)) (hU : ∀ j ∈ U, a ≤ j.val ∧ j.val+1 < b) :
      weight (polarized η U β f a b) t = weight (bondEnergy η U) (β*t) * weight (-fieldSites f n a b) t := by
    rw [polarized, sub_eq_add_neg, weight_split (((energy_field η U hf hU).smul_left β).neg_right), weight_scale]
  rw [h S hS, h T hT, correction, Matrix.mul_assoc, ← Matrix.mul_assoc (weight (bondEnergy η T) (-(β*t))),
    weight_neg_mul, Matrix.one_mul]

theorem polarized_split (f : One d) {k p : ℕ} (hk : k < p) (hp : p ≤ n+1) (j : Fin n) (hj : j.succ.val = p) :
    polarized η ((fromSite S k).erase j) β f k (n+1) =
      polarized η (untilSite S k p) β f k p + polarized η (fromSite S p) β f p (n+1) := by
  rw [polarized, polarized, polarized, cut_partition η S hk j hj, fieldSites_add f hk.le hp, smul_add]
  abel

theorem polarized_before (f : One d) (k p : ℕ) : Before p (polarized η (untilSite S k p) β f k p) :=
  ((untilSite_before η S k p).real β).sub (fieldSites_before f n k p)

theorem polarized_after (f : One d) (p : ℕ) : After p (polarized η (fromSite S p) β f p (n+1)) :=
  ((fromSite_after η S p).real β).sub (fieldSites_after f n p (n+1))

theorem segment_cut (hf : η.Conserves f) (hh : fᴴ = f) {k p : ℕ} (hk : k < p) (j : Fin n) (hj : j.succ.val = p) :
    ThermalCut p (polarized η (fromSite S k) β f k (n+1)) (polarized η (untilSite S k p) β f k p)
      (polarized η (fromSite S p) β f p (n+1)) 1
      (correction η (fromSite S k) ((fromSite S k).erase j) (β/2)) where
  full := polarized_herm _ _ _ hh _ _
  left := polarized_herm _ _ _ hh _ _
  right := polarized_herm _ _ _ hh _ _
  before := polarized_before _ _ _ _ _ _
  after := polarized_after _ _ _ _ _
  factor := by
    have hS : ∀ i ∈ fromSite S k, k ≤ i.val ∧ i.val+1 < n+1 := fun i hi => ⟨(mem_filter.mp hi).2, by omega⟩
    have hp : p ≤ n+1 := by rw [← hj]; exact j.succ.isLt.le
    rw [polarized_ratio η β hf hS (fun i hi => hS i (mem_of_mem_erase hi)), polarized_split η S β f hk hp j hj,
      weight_split (commute_separate (polarized_before η S β f k p) (polarized_after η S β f p)),
      ← Matrix.mul_assoc, mul_one_div]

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

def localSegmentCut (hf : η.Conserves f) (hh : fᴴ = f) {k p : ℕ} (hk : k < p) (j : Fin n) (hj : j.succ.val = p)
    {M : ℝ} (hm : correctionBound η (β/2) ≤ M) :
    LocalCut p (polarized η (fromSite S k) β f k (n+1)) (polarized η (fromSite S p) β f p (n+1)) 1 M where
  L := polarized η (untilSite S k p) β f k p
  E := correction η (fromSite S k) ((fromSite S k).erase j) (β/2)
  piece := segmentPiece η (fromSite S k) (β/2) j
  cut := segment_cut η S β hf hh hk j hj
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

theorem segment_cuts (hf : η.Conserves f) (hh : fᴴ = f) {M : ℝ} (hm : correctionBound η (β/2) ≤ M) :
    Cuts (fun k => polarized η (fromSite S k) β f k (n+1)) 1 M where
  herm _ := polarized_herm _ _ _ hh _ _
  cut k p hk hp := ⟨localSegmentCut η S β hf hh hk ⟨p-1, by omega⟩
    (by simp only [Fin.val_succ]; omega) hm⟩

end Kpz.ThermalState
