import Gacs.SparseProb
import Gacs.Registers
import Gacs.PositiveRates

/-!
# From correction on sparse sets to stable trajectories

For each point of a proposed trajectory, a finite descent suffices.
A correct start supplies the assertion at the top level. Away from
non-sparse errors, correctness at each larger scale gives correctness
at the next smaller one. The windows can depend on the point, while
their number per level is bounded uniformly.

This file proves the reduction including the sum over scales and the use
of a one-step time shift for the second trajectory. It does not construct
a rule with the required deterministic correction property.
-/

open MeasureTheory
open scoped ENNReal

namespace Gacs

variable {S : Type*} {f : Rule S} {y : History ℤ S} {T P w N : ℕ}

/-- Deterministic hypothesis for the final descent in Gács's 1986 argument.
The assertion `L k` may depend on the realized history. The regions and covers
are fixed before the history is chosen. -/
def SparseDescent (T P w N : ℕ) (f : Rule S) (y : History ℤ S) : Prop :=
  ∀ (t : ℕ) (x : ℤ), ∃ (B : ℕ → Set (ℤ × ℤ)) (I : ℕ → Fin N → Set (ℤ × ℤ)),
    (∀ k i, IsWindow T P w k (I k i)) ∧ (∀ k, B k ⊆ ⋃ i, I k i) ∧
    ∀ η : History ℤ S, η 0 = y 0 → ∃ (r : ℕ) (L : ℕ → Prop),
      L r ∧ (∀ k < r, L (k+1) → Sparse T P w k (errorSet (fun _ => f.step) η ∩ B k) → L k) ∧
      (L 0 → η t x = y t x)

theorem descend_to_zero {r : ℕ} {L : ℕ → Prop}
    (htop : L r) (h : ∀ k < r, L (k+1) → L k) : L 0 := by
  induction r with
  | zero => exact htop
  | succ r ih => exact ih (h r (by omega) htop) fun k hk => h k (by omega)

/-- Bound on the sum of non-sparsity probabilities over *all* scales. -/
theorem measure_bad_scale_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : Ω → Set (ℤ × ℤ)) (hT : 0 < T) (hP : 0 < P) (hw : 0 < w)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hq : 2 * (w : ℝ)^2 * (tileCount T P : ℝ)^2 * ρ ≤ 2⁻¹)
    (hE : ∀ H : Finset (ℤ × ℤ),
      μ {ω | (↑H : Set (ℤ × ℤ)) ⊆ E ω} ≤ ENNReal.ofReal ρ ^ H.card)
    (B : ℕ → Set (ℤ × ℤ)) (I : ℕ → Fin N → Set (ℤ × ℤ))
    (hI : ∀ k i, IsWindow T P w k (I k i)) (hB : ∀ k, B k ⊆ ⋃ i, I k i) :
    μ (⋃ k, {ω | ¬ Sparse T P w k (E ω ∩ B k)}) ≤
      ENNReal.ofReal (72 * N * (w : ℝ)^2 * ρ) := by
  let q := 2 * (w : ℝ)^2 * (tileCount T P : ℝ)^2 * ρ
  have hq0 : 0 ≤ q := by unfold q; positivity
  have hq1 : q ≤ (2 : ℝ)⁻¹ := hq
  have hm : (tileCount T P : ℝ) ≠ 0 := by exact_mod_cast (tileCount_pos T P).ne'
  have hbound (k : ℕ) : 2 / (tileCount T P : ℝ)^2 * q ^ 2 ^ k ≤
      4 * (w : ℝ)^2 * ρ * (2⁻¹)^k := by
    calc _ ≤ 2 / (tileCount T P : ℝ)^2 * q ^ (k+1) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact pow_le_pow_of_le_one hq0 (hq1.trans (by norm_num)) Nat.lt_two_pow_self
      _ = 4 * (w : ℝ)^2 * ρ * q^k := by
          rw [pow_succ]
          unfold q
          field_simp
          ring
      _ ≤ _ := by gcongr
  refine (measure_iUnion_le _).trans ?_
  calc _ ≤ ∑' k : ℕ, ENNReal.ofReal (36 * N * (w : ℝ)^2 * ρ) * ((2 : ℝ≥0∞)⁻¹)^k := by
          refine tsum_le_tsum fun k => ?_
          refine (measure_not_sparse_le_windows hT hP hw μ E ρ hρ hE k N (I k)
            (hI k) (B k) (hB k)).trans ?_
          have e : ENNReal.ofReal (9 * (N : ℝ)) = 9 * (N : ℝ≥0∞) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
            norm_num
          rw [← e, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_inv_of_pos (by norm_num),
            ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          exact (mul_le_mul_of_nonneg_left (hbound k) (by positivity : 0 ≤ 9 * (N : ℝ))).trans
            (le_of_eq (by ring))
    _ = _ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
          show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by
            conv => lhs; lhs; rw [← ENNReal.inv_two_add_inv_two]
            exact ENNReal.add_sub_cancel_right (by finiteness),
          inv_inv, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

variable [MeasurableSpace S]

theorem SparseDescent.error_le (hd : SparseDescent T P w N f y)
    (hT : 0 < T) (hP : 0 < P) (hw : 0 < w)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hq : 2 * (w : ℝ)^2 * (tileCount T P : ℝ)^2 * ρ ≤ 2⁻¹)
    {μ : Measure (History ℤ S)} (h0 : ∀ᵐ η ∂μ, η 0 = y 0)
    (hp : ProductBounded (fun _ => f.step) (ENNReal.ofReal ρ) μ)
    (t : ℕ) (x : ℤ) :
    μ {η | η t x ≠ y t x} ≤ ENNReal.ofReal (72 * N * (w : ℝ)^2 * ρ) := by
  obtain ⟨B, I, hI, hB, hgood⟩ := hd t x
  refine (measure_mono_ae ?_).trans (measure_bad_scale_le μ _ hT hP hw hρ hq
    hp.subset_errorSet_le B I hI hB)
  filter_upwards [h0] with η hη
  intro hne
  by_contra h
  obtain ⟨r, L, hr, hstep, hread⟩ := hgood η hη
  refine hne (hread (descend_to_zero hr fun k hk hL => hstep k hk hL ?_))
  by_contra hb
  exact h (Set.mem_iUnion.mpr ⟨k, hb⟩)

theorem SparseDescent.stable (hd : SparseDescent T P w N f y)
    (hT : 0 < T) (hP : 0 < P) (hw : 0 < w) (hN : 0 < N)
    (hy : IsTrajectory f.step y) : StableTrajectory f y := by
  refine ⟨hy, fun δ hδ => ?_⟩
  have hm : 0 < (tileCount T P : ℝ) := by exact_mod_cast tileCount_pos T P
  let A := 2 * (w : ℝ)^2 * (tileCount T P : ℝ)^2
  let D := 72 * (N : ℝ) * (w : ℝ)^2
  have hA : 0 < A := by unfold A; positivity
  have hD : 0 < D := by unfold D; positivity
  let ρ := min (2⁻¹ / A) (δ / D)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hq : A * ρ ≤ 2⁻¹ := (le_div_iff₀' hA).mp (min_le_left _ _)
  have he : D * ρ ≤ δ := (le_div_iff₀' hD).mp (min_le_right _ _)
  exact ⟨ρ, hρ, fun _ _ h0 hp t x =>
    (hd.error_le hT hP hw hρ.le hq h0 hp t x).trans (ENNReal.ofReal_le_ofReal he)⟩

/-- Insert the unperturbed preparation as a new first row. -/
def prepend (a : ℤ → S) (η : History ℤ S) : History ℤ S
  | 0 => a
  | t+1 => η t

theorem measurable_prepend (a : ℤ → S) : Measurable (prepend a) := by
  apply Measurable.of_eval
  rintro (_ | t)
  · exact measurable_const
  · exact measurable_pi_apply t

variable [MeasurableSingletonClass S] [Fintype S]

theorem ProductBounded.prepend {ρ : ℝ≥0∞} {μ : Measure (History ℤ S)}
    (h : ProductBounded (fun _ => f.step) ρ μ) (a : ℤ → S)
    (h0 : ∀ᵐ η ∂μ, η 0 = f.step a) :
    ProductBounded (fun _ => f.step) ρ (μ.map (Gacs.prepend a)) := by
  intro H
  have hm : MeasurableSet {η | ∀ p ∈ H, p ∈ violSetT (fun _ => f.step) η} := by
    simp only [Set.ofPred_forall]
    exact H.measurableSet_biInter fun p _ => measurableSet_violated f p.1 p.2
  rw [Measure.map_apply (measurable_prepend a) hm]
  by_cases hz : ∀ p ∈ H, p.1 ≠ 0
  · let d := fun p : ℕ × ℤ => (p.1 - 1, p.2)
    have he : (H.image d).card = H.card := by
      refine Finset.card_image_of_injOn fun p hp q hq h => ?_
      have hp0 := hz p hp
      have hq0 := hz q hq
      simp only [d, Prod.mk.injEq] at h
      exact Prod.ext (by omega) h.2
    rw [← he]
    refine (measure_mono ?_).trans (h _)
    intro η hη p hp
    obtain ⟨⟨t, x⟩, hx, rfl⟩ := Finset.mem_image.mp hp
    cases t with
    | zero => exact (hz _ hx rfl).elim
    | succ t => exact hη _ hx
  · push Not at hz
    obtain ⟨⟨t, x⟩, hx, ht⟩ := hz
    change t = 0 at ht
    subst t
    refine (measure_mono_null_ae ?_ (measure_empty (μ := μ))).le.trans zero_le
    filter_upwards [h0] with η hη
    intro he
    exact (he (0,x) hx (congrFun hη x)).elim

theorem StableTrajectory.advance (hy : StableTrajectory f y) :
    StableTrajectory f (fun t => y (t+1)) := by
  refine ⟨fun t x => hy.1 (t+1) x, fun δ hδ => ?_⟩
  obtain ⟨ρ, hρ, h⟩ := hy.2 δ hδ
  refine ⟨ρ, hρ, ?_⟩
  intro μ hμ h0 hp t x
  have hm := measurable_prepend (y 0)
  have hμ' := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hμ
  have hi : ∀ᵐ η ∂μ.map (prepend (y 0)), η 0 = y 0 := by
    apply (ae_map_iff hm.aemeasurable ((measurable_pi_apply 0) (measurableSet_singleton (y 0)))).2
    exact ae_of_all _ fun η => rfl
  have hs : ∀ᵐ η ∂μ, η 0 = f.step (y 0) :=
    h0.mono fun η he => he.trans (funext (hy.1 0))
  have ha := h _ hμ' hi (hp.prepend (y 0) hs) (t+1) x
  have hmeas : MeasurableSet {η : History ℤ S | η (t+1) x ≠ y (t+1) x} :=
    (measurable_coord (t+1) x) (measurableSet_singleton (y (t+1) x)).compl
  rw [Measure.map_apply hm hmeas] at ha
  exact ha

/-- Purely deterministic sufficient condition. The second trajectory is the
first advanced one step, as in Section 11 of Gács (1986). -/
def HierarchicalRule : Prop :=
  ∃ (n T P w N : ℕ) (f : Rule (Fin n)) (y : History ℤ (Fin n)),
    0 < T ∧ 0 < P ∧ 0 < w ∧ 0 < N ∧ IsTrajectory f.step y ∧
    (∀ t x, y t x ≠ y (t+1) x) ∧ SparseDescent T P w N f y

theorem HierarchicalRule.gacs (h : HierarchicalRule) : Gacs1986Theorem := by
  obtain ⟨n, T, P, w, N, f, y, hT, hP, hw, hN, hy, hne, hd⟩ := h
  have hs := hd.stable hT hP hw hN hy
  exact ⟨n, f, y, _, hs, hs.advance, hne⟩

theorem HierarchicalRule.refutes (h : HierarchicalRule) : ¬PositiveRatesConjecture :=
  h.gacs.refutes

end Gacs
