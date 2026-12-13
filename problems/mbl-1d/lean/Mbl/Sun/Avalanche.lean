module

public import Mbl.Sun.AvalancheAtom
public import Mbl.Sun.AvalancheRadius

/-!
# Probability of any change outside a finite inclusion

The supremum in the statement is taken inside the disorder average.
It ranges over every finite volume and all real times. The same
random variable also controls the infinite word obtained by taking
the volume limit before increasing the observed window.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Avalanche

open Matrix Sequence MeasureTheory Mbl.Memory Filter
open scoped Matrix.Norms.L2Operator Topology

variable {Ω : Type*} [MeasurableSpace Ω] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [DecidableEq κ]

lemma changed_le_one {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (u : ι → κ) (t : ℝ) :
    changed H u t ≤ 1 := by
  rw [changed, div_le_iff₀ (by positivity), one_mul, Finset.sum_comm]
  have hu := propagator_unitary hH.isSelfAdjoint t
  refine (Finset.sum_le_sum (g := fun _ => (1:ℝ)) fun j _ => ?_).trans_eq (by simp)
  rw [← unitary_column hu j]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · exact Complex.normSq_nonneg _
  · exact le_rfl

omit [Nonempty ι] in
private lemma continuous_record (u : ι → κ) (t : ℝ) :
    Continuous (fun H : Matrix ι ι ℂ => changed H u t) := by
  have he : Continuous (fun H : Matrix ι ι ℂ => propagator H t) := by
    let : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
    exact NormedSpace.exp_continuous.comp
      (show Continuous (fun H : Matrix ι ι ℂ => t • (Complex.I • H)) by fun_prop)
  unfold changed
  refine (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_).div_const _
  by_cases h : u i = u j
  · simp only [ite_eq_left h]
    exact continuous_const
  simp only [ite_eq_right h]
  exact Complex.continuous_normSq.comp (he.matrix_elem i j)

lemma measurable_change_sup {H : Ω → Matrix ι ι ℂ} (hm : StronglyMeasurable H)
    (hh : ∀ x, (H x).IsHermitian) (u : ι → κ) :
    Measurable (fun x => ⨆ t, changed (H x) u t) := by
  let : MeasurableSpace (Matrix ι ι ℂ) := borel _
  let : BorelSpace (Matrix ι ι ℂ) := ⟨rfl⟩
  let f (t : ℝ) (A : Matrix ι ι ℂ) := min 1 (changed A u t)
  have hb (A : Matrix ι ι ℂ) : BddAbove (Set.range fun t => f t A) :=
    ⟨1, by rintro _ ⟨t,rfl⟩; exact min_le_left _ _⟩
  have hs : LowerSemicontinuous (fun A => ⨆ t, f t A) :=
    lowerSemicontinuous_ciSup hb fun t =>
      (continuous_const.min (continuous_record u t)).lowerSemicontinuous
  have he : (fun x => ⨆ t, changed (H x) u t) = (fun A => ⨆ t, f t A) ∘ H := by
    funext x
    simp only [Function.comp_apply, f, min_eq_right (changed_le_one (hh x) u _)]
  rw [he]
  exact hs.measurable.comp hm.measurable

end Mbl.Sun.Avalanche

namespace Mbl.Sun.Avalanche.Process

open Matrix Sequence MeasureTheory Mbl.Memory Filter
open scoped Matrix.Norms.L2Operator Topology

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (P : Process Ω ι)

/-- The worst probability of any disagreement from bit k onward,
with the bath omitted from the readout. -/
def wordSup (k : ℕ) (x : Ω) := ⨆ n, ⨆ t, (P.chain x).wordChange k n (P.field x) t

omit [MeasurableSpace Ω] in
lemma wordSup_le (k : ℕ) (x : Ω) : P.wordSup k x ≤ P.loss k x :=
  ciSup_le fun n => ciSup_le fun t => P.wordChange_le k n x t

omit [MeasurableSpace Ω] in
lemma wordChange_le_sup (k n : ℕ) (x : Ω) (t : ℝ) :
    (P.chain x).wordChange k n (P.field x) t ≤ P.wordSup k x := by
  let f (n : ℕ) := (P.chain x).wordChange k n (P.field x)
  have ht (n : ℕ) : BddAbove (Set.range (f n)) :=
    ⟨P.loss k x, by rintro _ ⟨u,rfl⟩; exact P.wordChange_le k n x u⟩
  have hn : BddAbove (Set.range fun n => ⨆ u, f n u) :=
    ⟨P.loss k x, by rintro _ ⟨j,rfl⟩; exact ciSup_le fun u => P.wordChange_le k j x u⟩
  exact (le_ciSup (ht n) t).trans (le_ciSup hn n)

omit [MeasurableSpace Ω] in
lemma wordSup_mem (k : ℕ) (x : Ω) : P.wordSup k x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(changed_nonneg _ _ _).trans (P.wordChange_le_sup k 0 x 0),
    ciSup_le fun n => ciSup_le fun t => changed_le_one (P.matrix_hermitian n x) _ t⟩

omit [MeasurableSpace Ω] in
theorem infinite_le_sup {x : Ω} (hi : Summable fun n => (P.chain x).increment n (P.field x))
    (k : ℕ) (t : ℝ) : (P.chain x).infiniteChange k (P.field x) t ≤ P.wordSup k x := by
  refine ciSup_le fun m =>
    le_of_tendsto (((P.chain x).window_limit hi k m).at_time t)
      (Eventually.of_forall fun n => ?_)
  unfold Chain.finiteChange
  rw [readout_exterior]
  refine le_trans ?_ (P.wordChange_le_sup k n x t)
  unfold Chain.wordChange
  apply changed_coarsen
  intro i j he
  exact congrArg (fun (a : States Unit n) (b : Fin (m+1)) => bit n a b.val) he

namespace Controls

variable {P} {μ : Measure Ω} {s : ℕ} {D ρ g α : ℝ} {a B : ℕ → ℝ}

theorem measurable_wordSup (h : P.Controls μ a B) (k : ℕ) : Measurable (P.wordSup k) :=
  Measurable.iSup fun n =>
    measurable_change_sup (h.measurable_matrix n) (P.matrix_hermitian n) (exterior k n)

variable [IsProbabilityMeasure μ]

theorem integrable_wordSup (h : P.Controls μ a B) (k : ℕ) : Integrable (P.wordSup k) μ :=
  Integrable.of_bound (h.measurable_wordSup k).aestronglyMeasurable 1
    (Eventually.of_forall fun x => (Real.norm_of_nonneg (P.wordSup_mem k x).1).trans_le
      (P.wordSup_mem k x).2)

/-- For each positive number of arms, one simultaneous estimate for
all exterior bits, times and volumes. The first s R bits are omitted. -/
theorem word (h : P.Controls μ (fun _ => ρ) (strength s g α))
    (hD : (Fintype.card ι : ℝ) ≤ D) (hs : 0 < s) (hg : 0 < g) (ha : 0 < α)
    (hq : ratio s α < 1) :
    (∀ R, (∫ x, P.wordSup (s*R) x ∂μ) ≤
      prefactor s ρ (ratio s α) * g * Real.sqrt D * (ratio s α)^(R+1)) ∧
    ∀ᵐ x ∂μ, Tendsto (fun R => P.wordSup (s*R) x) atTop (𝓝 0) ∧
      ∀ k t, (P.chain x).infiniteChange k (P.field x) t ≤ P.wordSup k x := by
  refine ⟨fun R => (integral_mono (h.integrable_wordSup _) (h.integrable_loss _)
    (P.wordSup_le _)).trans (h.shells hD hs hg ha hq R), ?_⟩
  filter_upwards [h.shells_ae hD hs hg ha hq,
    h.summable_interaction hs hg ha ((ratio_ge s ha.le).trans_lt hq)] with x hx hi
  exact ⟨squeeze_zero (fun R => (P.wordSup_mem _ x).1) (fun R => P.wordSup_le _ x) hx,
    P.infinite_le_sup hi⟩

end Controls

end Mbl.Sun.Avalanche.Process
