module

public import Mbl.Memory.Chain
public import Mbl.Memory.Sign

/-!
# Exact conserved local spins

If no active transverse field lies in the interaction boundary of a
finite region, the local commutator recursion may be continued indefinitely.
Under a classical gap condition the operator series converges. Spectral
rounding gives a traceless conserved sign, supported on the region and
its boundary, even when the exterior Hamiltonian has degeneracies.

-/

@[expose] public section

noncomputable section

namespace Mbl.Memory

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Ising

open Filter
open scoped Topology

variable {I : Type*} [DecidableEq I] [Fintype I]
    {V : I → ℝ} {D : Bits I → ℝ} {S T : Finset I} {j : I}
    {A C : Matrix (Bits I) (Bits I) ℂ} {M δ a : ℝ}

theorem siteZ_trace (j : I) : trace (siteZ j) = 0 := by
  rw [siteZ, realDiag, Matrix.trace_diagonal, ← Complex.ofReal_sum]
  have h : ∑ x, spin j x = -∑ x, spin j x := by
    rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp (flipEquiv j) (spin j)]
    refine Finset.sum_congr rfl fun x _ => ?_
    change spin j (flip j x) = -spin j x
    cases hx : x j <;> simp [spin, hx]
  rw [show ∑ x, spin j x = 0 by linarith, Complex.ofReal_zero]

theorem Local.commZ (h : Local V S A) (hj : j ∉ S) : Commute A (siteZ j) := by
  apply Matrix.ext
  intro x y
  rw [siteZ, realDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases he : A x y = 0
  · rw [he, zero_mul, mul_zero]
  · simp only [spin, h.support x y he j hj, mul_comm]

theorem Local.commX (h : Local V S A) (hj : j ∉ S) (hv : V j ≠ 0) : Commute A (siteX j) := by
  apply Matrix.ext
  intro x y
  rw [mul_siteX, siteX_mul]
  simpa only [flip_flip] using (h.fixed j hv hj x (flip j y)).symm

theorem local_of_commute (hz : ∀ i ∉ S, Commute A (siteZ i))
    (hx : ∀ i ∉ S, V i ≠ 0 → Commute A (siteX i)) : Local V S A where
  support x y h i hi := by
    have he := congrArg (fun B : Matrix (Bits I) (Bits I) ℂ => B x y) (hz i hi).eq
    rw [siteZ, realDiag, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (A x y)] at he
    have hs : spin i y = spin i x := Complex.ofReal_injective (mul_right_cancel₀ h he)
    by_contra hne
    have hd := spin_diff hne
    rw [hs, sub_self, abs_zero] at hd
    norm_num at hd
  fixed i hv hi x y := by
    have he := congrArg (fun B : Matrix (Bits I) (Bits I) ℂ => B (flip i x) y) (hx i hi hv).eq
    rw [mul_siteX, siteX_mul, flip_flip] at he
    exact he

theorem Local.inherit (h : Local V S A) (hf : ∀ X, Commute A X → Commute C X) :
    Local V S C :=
  local_of_commute (fun _ hi => hf _ (h.commZ hi)) (fun _ hi hv => hf _ (h.commX hi hv))

theorem Local.limit {Q : ℕ → Matrix (Bits I) (Bits I) ℂ}
    (hq : ∀ n, Local V S (Q n)) (hl : Tendsto Q atTop (𝓝 A)) : Local V S A := by
  have hc (X) (he : ∀ n, Commute (Q n) X) : Commute A X :=
    tendsto_nhds_unique ((hl.mul_const X).congr' (Eventually.of_forall fun n => (he n).eq))
      (hl.const_mul X)
  exact local_of_commute (fun _ hi => hc _ fun n => (hq n).commZ hi)
    (fun _ hi hv => hc _ fun n => (hq n).commX hi hv)

/-- No matrix elements or diagonal dependence outside the specified region. -/
def Supported (T : Finset I) (A : Matrix (Bits I) (Bits I) ℂ) : Prop :=
  Local (fun _ => 1) T A

theorem Local.correction_supported (h : Local V S A) (ha : Supported T A)
    (hst : S ⊆ T) (hd : Influence D S T) : Supported T (correction D V A) where
  support := (h.correction_local hst (hd.spread fun _ hi _ => hi)).support
  fixed i _ hi x y := by
    have he : drive V A (flip i x) (flip i y) = drive V A x y := by
      rw [h.drive_apply, h.drive_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [flip_comm l i y, flip_comm l i x,
        Local.fixed ha i one_ne_zero hi, Local.fixed ha i one_ne_zero hi]
    simp only [correction, Matrix.of_apply, he]
    by_cases hn : drive V A x y = 0
    · simp [hn]
    · rw [hd.spread (V := fun _ => 1) (fun _ hj _ => hj) i one_ne_zero hi x y
        (h.drive_local.support x y hn)]

/-- A classically separated region with no active transverse field on
its interaction boundary. The fields and interactions beyond that
boundary need not be small. -/
structure Island (D : Bits I → ℝ) (V : I → ℝ) (S T : Finset I) (M δ a : ℝ) : Prop where
  subset : S ⊆ T
  range : Influence D S T
  frozen : ∀ i ∈ T, V i ≠ 0 → i ∈ S
  gap : Gap D S δ
  mass : ∑ i ∈ S, |V i| ≤ M
  positive : 0 < δ
  nonnegative : 0 ≤ a
  small : 2 * M ≤ a * δ
  contraction : a < 1

namespace Island

variable (h : Island D V S T M δ a) (hj : j ∈ S)
include h hj

omit [Fintype I] in
theorem control (k : ℕ) : Control D V j (fun _ => S) k M δ a :=
  ⟨hj, monotone_const, fun _ _ => h.range.spread h.frozen, fun _ _ => h.gap,
    h.mass, h.positive, h.nonnegative, h.small⟩

theorem layer_supported (k : ℕ) : Supported T (layer D V j k) := by
  induction k with
  | zero => exact siteZ_local (h.subset hj) _
  | succ r ih =>
    exact ((h.control hj r).layer_local le_rfl).correction_supported ih h.subset h.range

theorem truncation_supported (k : ℕ) : Supported T (truncation D V j k) := by
  induction k with
  | zero =>
    rw [truncation_zero]
    exact siteZ_local (h.subset hj) _
  | succ r ih =>
    rw [truncation_succ]
    exact Local.add ih (h.layer_supported hj _)

theorem summable : Summable (layer D V j) :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one h.nonnegative h.contraction)
    (fun n => (h.control hj n).layer_bound le_rfl)

theorem truncation_tendsto :
    Tendsto (truncation D V j) atTop (𝓝 (∑' r, layer D V j r)) :=
  (h.summable hj).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

theorem commutator_tendsto :
    Tendsto (fun n => hamiltonian D V * truncation D V j n -
      truncation D V j n * hamiltonian D V) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => (h.control hj n).commutator_bound) ?_
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one h.nonnegative h.contraction).const_mul (2 * M)

/-- The series itself converges to a Hermitian conserved observable.
Its support includes at most the island and its interaction boundary. -/
theorem exact_observable :
    ∃ Q : Matrix (Bits I) (Bits I) ℂ, Q.IsHermitian ∧ Commute (hamiltonian D V) Q ∧
      Local V S Q ∧ Supported T Q ∧ ‖siteZ j - Q‖ ≤ a / (1 - a) := by
  have ht := h.truncation_tendsto hj
  refine ⟨_, ?_, ?_, Local.limit (fun n => (h.control hj n).truncation_local le_rfl) ht,
    Local.limit (h.truncation_supported hj) ht, ?_⟩
  · exact tendsto_nhds_unique (ht.star.congr' (Eventually.of_forall fun n =>
      (truncation_hermitian D V j n).isSelfAdjoint.star_eq)) ht
  · exact sub_eq_zero.mp (tendsto_nhds_unique
      ((ht.const_mul _).sub (ht.mul_const _)) (h.commutator_tendsto hj))
  · exact le_of_tendsto (ht.const_sub _).norm
      (Eventually.of_forall fun n => (h.control hj n).distance_bound h.contraction)

/-- A strictly local traceless Hermitian involution commuting with the
entire finite-volume Hamiltonian. Its distance from the physical spin is
controlled in operator norm. -/
theorem exact_sign (ha : a < 1 / 2) :
    ∃ R : Matrix (Bits I) (Bits I) ℂ, R.IsHermitian ∧ R * R = 1 ∧ trace R = 0 ∧
      Commute (hamiltonian D V) R ∧ Local V S R ∧ Supported T R ∧
      ‖siteZ j - R‖ ≤ 2 * (a / (1 - a)) := by
  obtain ⟨Q, hq, hc, hl, ht, hd⟩ := h.exact_observable hj
  obtain ⟨R, hr, hrr, hf, he⟩ :=
    exists_rounded_sign hq (unitary_of_sign (siteZ_hermitian j) (siteZ_sq j))
  have hb := he.trans (mul_le_mul_of_nonneg_left hd (by norm_num))
  refine ⟨R, hr, hrr, ?_, (hf _ hc.symm).symm, hl.inherit hf, Local.inherit ht hf, hb⟩
  have hd' : a / (1 - a) < 1 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  exact (near_sign_trace (siteZ_hermitian j) (siteZ_sq j) hrr (hb.trans_lt (by linarith))).trans
    (siteZ_trace j)

/-- Uniform memory for all real times and the stronger infinite-time
Cesàro estimate. Both bounds use the unrounded conserved observable. -/
theorem memory :
    (∀ t : ℝ, ‖orbit (hamiltonian D V) (siteZ j) t - siteZ j‖ ≤ 2 * (a / (1 - a)) ∧
      1 - corr (hamiltonian D V) (siteZ j) t ≤ 2 * (a / (1 - a)) ^ 2) ∧
      1 - plateau (hamiltonian_hermitian D V) (siteZ j) ≤ (a / (1 - a)) ^ 2 := by
  obtain ⟨Q, _, hc, _, _, hd⟩ := h.exact_observable hj
  have hs := (hsSq_le_sq_opNorm _).trans (pow_le_pow_left₀ (norm_nonneg _) hd 2)
  have hh := hamiltonian_hermitian D V
  exact ⟨fun t => ⟨(all_time_motion hh.isSelfAdjoint _ hc t).trans
    (mul_le_mul_of_nonneg_left hd (by norm_num)),
    (corr_deficit_le_hsSq hh (siteZ_hermitian j) (siteZ_sq j) hc t).trans
      (mul_le_mul_of_nonneg_left hs (by norm_num))⟩,
    (sign_plateau_deficit_le hh (siteZ_hermitian j) (siteZ_sq j) hc).trans hs⟩

end Island

open MeasureTheory Mbl.Probability
open scoped ENNReal

/-- Simultaneous control of all sites of a finite region and all transverse
fields which vanish on its interaction boundary. -/
theorem island_failure_measure {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]
    {q : ℝ → ℝ≥0∞} {W : Bits I → ℝ}
    (hw : Influence W S T) (hst : S ⊆ T) (hμ : ∀ i ∈ S, ConditionalBound μ i q)
    (hδ : 0 < δ) (ha : 0 ≤ a) (hsmall : 2 * M ≤ a * δ) (ha1 : a < 1) :
    μ {h | ∃ V, (∀ i ∈ T, V i ≠ 0 → i ∈ S) ∧ (∑ i ∈ S, |V i|) ≤ M ∧
      ¬ Island (energy W h) V S T M δ a} ≤
        (2 : ℝ≥0∞) ^ (T.card + S.card) * q δ := by
  refine (measure_mono ?_).trans (gap_failure_measure hw hst hμ hδ.le)
  rintro h ⟨V, hv, hm, hi⟩ hg
  exact hi ⟨hst, hw.energy hst h, hv, hg, hm, hδ, ha, hsmall, ha1⟩

end Ising
end Mbl.Memory
