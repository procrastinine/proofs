module

public import Mbl.Localization.TrimCurrent
public import Mbl.Localization.RandomSplit

/-!
# Exchange barriers with a uniform current bound

A balanced assignment of modes gives a bound on energy transmission
which depends on correlations across the contacts alone. For random
exchange segments this yields an exponentially small energy current
with no prefactor for the length of the segment, the widths of the
contacts, or the external systems.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset MeasureTheory Mbl.Memory Mbl.Memory.Ising Mbl.Memory.ProductSystem
open scoped ENNReal Matrix.Norms.L2Operator

open Mbl.Probability

namespace Bridge

variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → ℤ} {L R : Finset I}
    {a b : ℤ} {q : ℝ} {H A : Matrix I I ℝ} {M t ρ β s r C ε : ℝ} {x : I → ℝ}

/-- Bound for the energy assigned to either external system when the
segment has n sites and the sum of square roots of its cross-contact
correlations is at most w. -/
def storage (n : ℕ) (M w : ℝ) := n * M + 4 * M * w

/-- The corresponding energy current bound. -/
def currentLimit (M w : ℝ) := 8 * M ^ 2 * w

theorem balanced_estimates {D : Type*} [CStarAlgebra D] (F : CAR I D)
    {U : Modes H} (hh : H.IsHermitian)
    (hz : ∀ i j, touches L i j → touches R i j → H i j = 0)
    (hM : 0 ≤ M) (he : ∀ k, |U.energy k| ≤ M)
    {W : I → I → ℝ} (hw : ∀ i j, 0 ≤ W i j)
    (hc : ∀ i ∈ L, ∀ j ∈ R, U.overlap i j ≤ W i j ^ 2)
    {w : ℝ} (hs : ∑ i ∈ L, ∑ j ∈ R, W i j ≤ w) :
    let P := U.filtered (U.balance L R)
    let Q := trim H P L R
    let c := storage (Fintype.card I) M w
    ‖F.lift Q‖ ≤ c ∧ ‖F.lift (H - Q)‖ ≤ c ∧
    ‖F.lift Q * F.lift (H - Q) - F.lift (H - Q) * F.lift Q‖ ≤ currentLimit M w := by
  let P := U.filtered (U.balance L R)
  let Q := trim H P L R
  have ht : CurrentBound (F.lift H) (F.lift Q - F.lift P) M (4 * M * w) :=
    (trim_current F hh hz hM he hw hc).mono hM (mul_le_mul_of_nonneg_left hs (by positivity))
  have hp : ‖F.lift P‖ ≤ Fintype.card I * M :=
    F.lift_norm_levels (U.refilter _) (fun k => (U.balance_le he L R k).1)
  have hb : ‖F.lift (H - P)‖ ≤ Fintype.card I * M := by
    unfold P
    rw [U.balance_complement]
    exact F.lift_norm_levels (U.refilter _) (fun k => (U.balance_le he L R k).2)
  change ‖F.lift Q‖ ≤ _ ∧ ‖F.lift (H - Q)‖ ≤ _ ∧
    ‖F.lift Q * F.lift (H - Q) - F.lift (H - Q) * F.lift Q‖ ≤ _
  constructor
  · have heq : F.lift Q = F.lift P + (F.lift Q - F.lift P) := by abel
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add hp ht.norm)
  constructor
  · have heq : F.lift (H - Q) = F.lift (H - P) - (F.lift Q - F.lift P) := by
      rw [F.lift_sub, F.lift_sub]
      abel
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add hb ht.norm)
  · have hcom : Commute (F.lift P) (F.lift H) := F.filtered_commute U _
    have hid : F.lift Q * F.lift (H - Q) - F.lift (H - Q) * F.lift Q =
        (F.lift Q - F.lift P) * F.lift H - F.lift H * (F.lift Q - F.lift P) := by
      rw [F.lift_sub, mul_sub, sub_mul, sub_mul, mul_sub, hcom.eq]
      abel
    rw [hid]
    exact ht.current.trans_eq (by unfold currentLimit; ring)

/-- A general profile of cross-contact correlations bounds the current
across the segment in the full spin operator norm. -/
theorem balanced_split (hp : Function.Injective p) (hLR : Ends p L R)
    (ha : PathMatrix p H) (hh : H.IsHermitian) {U : Modes H}
    (hM : 0 ≤ M) (he : ∀ a, |U.energy a| ≤ M)
    {W : I → I → ℝ} (hw : ∀ i j, 0 ≤ W i j)
    (hc : ∀ i ∈ L, ∀ j ∈ R, U.overlap i j ≤ W i j ^ 2)
    {w : ℝ} (hs : ∑ i ∈ L, ∑ j ∈ R, W i j ≤ w) :
    HasSplit L R (Spin.exchange H) (storage (Fintype.card I) M w) (currentLimit M w) := by
  let F := Spin.fermions hp
  let P := U.filtered (U.balance L R)
  let Q := trim H P L R
  have hq : Q.IsHermitian := trim_hermitian hh (U.filtered_hermitian _) _ _
  have hl : EndRegion p L := Or.inl hLR.lo
  have hr : EndRegion p R := Or.inr hLR.hi
  have hnorm := balanced_estimates F hh (hLR.cross_zero ha) hM he hw hc hs
  refine ⟨F.lift Q, F.lift (H - Q), ?_, F.lift_selfAdjoint (spectral hq),
    F.lift_selfAdjoint (spectral (hh.sub hq)), ?_, ?_, hnorm.1, hnorm.2.1, hnorm.2.2⟩
  · rw [Spin.exchange_eq hp ha, F.lift_sub]
    change F.lift H = _
    abel
  · exact hr.lift_onSites hp (fun _ _ ht => left_zero (hLR.cross_zero ha) P ht)
  · exact hl.lift_onSites hp (fun _ _ ht => right_zero H P R ht)

/-- The two energies have commutator norm at most
16 M² q^d / (1-q)², with M a bound on the one-particle energies and
d the distance between the contacts. -/
theorem Profile.split {U : Modes H} (hf : Profile p L R U q)
    (hp : Function.Injective p) (hLR : Ends p L R) (hg : Gap p L R a b)
    (ha : PathMatrix p H) (hh : H.IsHermitian)
    (hM : 0 ≤ M) (he : ∀ k, |U.energy k| ≤ M) (hq : 0 ≤ q) (hq' : q < 1) :
    let w := 2 * across q (b - a).toNat
    HasSplit L R (Spin.exchange H) (storage (Fintype.card I) M w) (currentLimit M w) := by
  refine balanced_split hp hLR ha hh hM he (W := fun i j => 2 * q ^ distance p i j)
    (fun i j => by positivity) hf ?_
  simp only [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hg.sum hp hq hq') (by norm_num)

variable {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]

/-- Outside a set of probability at most r^d / (1-r)² the segment
insulates every pair of external systems through its contacts.
The current bound has no factor for the segment length or contact
sizes. The bounded-field hypothesis is imposed inside the event. -/
theorem random_barrier (hμ : ∀ k, ConditionalBound μ k (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β)
    (hp : Function.Injective p) (ha : PathMatrix p A) (hh : A.IsHermitian)
    (he : Ends p L R) (hg : Gap p L R a b)
    (ht : 0 < t) (ht' : t ≤ 1) (h : Hopping A (t ^ 2))
    (hr : 0 ≤ r) (hr' : r < 1) (hb : failureRate ρ β s t ≤ r ^ 2)
    (hq : 0 ≤ q) (hq' : q < 1) (hd : decayRate M t ≤ q ^ 4) (hM : 0 ≤ M) :
    let d := (b - a).toNat
    let w := 2 * across q d
    μ {x | DiagonalBound A x M ∧ ¬ HasSplit L R (Spin.exchange (A + diagonal x))
        (storage (Fintype.card I) (M + 1) w) (currentLimit (M + 1) w)} ≤
      ENNReal.ofReal (across r d) := by
  refine (measure_mono ?_).trans
    (profile_failure hμ hρ hs hsβ hp ha hg ht ht' h hr hr' hb hq hq'.le hd)
  rintro x ⟨hx, hn⟩
  refine ⟨hx, modeBasis hh x, fun hf => hn ?_⟩
  exact hf.split hp he hg (Spin.path_diagonal ha x) (hh.add (Matrix.isHermitian_diagonal _))
    (by positivity) (Extension.energy_bound h (pow_le_one₀ ht.le ht') hx _) hq hq'

end Bridge

end Mbl.Localization
