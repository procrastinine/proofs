module

public import Mbl.Sun.AvalancheDraw
public import Mbl.Sun.AvalancheLoss

/-!
# An arbitrary random bath with fields drawn successively

The bath and all couplings can be random. At each step they are fixed
before sampling that field, whose conditional density can depend on
the past. The measure of the entire process need not be a product.
A deterministic chain with independently drawn fields is included.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Avalanche

open Matrix Sequence Mbl.Memory MeasureTheory ProbabilityTheory Filter
open scoped Matrix.Norms.L2Operator Topology

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Each sample specifies one chain and its field sequence. -/
structure Process (Ω : Type*) (ι : Type) [Fintype ι] [DecidableEq ι] where
  chain : Ω → Chain ι
  field : Ω → ℕ → ℝ

namespace Process

variable [Nonempty ι] (P : Process Ω ι)

def matrix (n : ℕ) (x : Ω) :=
  ((P.chain x).run n).H (take n (P.field x))

def increment (w : ℕ → ℝ) (n : ℕ) (x : Ω) :=
  (P.chain x).wordIncrement w n (P.field x)

def loss (k : ℕ) (x : Ω) := (P.chain x).wordLoss k (P.field x)

/-- The data specified before each new field is drawn need not include
anything besides the current Hamiltonian and new coupling. -/
structure Controls (P : Process Ω ι) (μ : Measure Ω) (ρ B : ℕ → ℝ) : Prop where
  first : Draw μ (fun x => (P.chain x).H) (fun x => (P.chain x).V)
    (fun x => P.field x 0) (ρ 0) (B 0)
  next : ∀ n, Draw μ (P.matrix n)
    (fun x => (P.chain x).W n (take n (P.field x)))
    (fun x => P.field x (n+1)) (ρ (n+1)) (B (n+1))

omit [MeasurableSpace Ω] in
lemma matrix_hermitian (n : ℕ) (x : Ω) : (P.matrix n x).IsHermitian :=
  ((P.chain x).run n).herm _

omit [MeasurableSpace Ω] in
lemma loss_mem (k : ℕ) (x : Ω) : P.loss k x ∈ Set.Icc (0:ℝ) 2 :=
  (P.chain x).wordLoss_mem k (P.field x)

omit [MeasurableSpace Ω] in
theorem wordChange_le (k n : ℕ) (x : Ω) (t : ℝ) :
    (P.chain x).wordChange k n (P.field x) t ≤ P.loss k x :=
  (P.chain x).wordChange_le k n (P.field x) t

omit [MeasurableSpace Ω] in
lemma increment_nonneg (w : ℕ → ℝ) (n : ℕ) (x : Ω) : 0 ≤ P.increment w n x :=
  (P.chain x).wordIncrement_nonneg w n (P.field x)

omit [MeasurableSpace Ω] in
lemma loss_le (w : ℕ → ℝ) (hw : ∀ j, 0 < w j) (k : ℕ) (x : Ω) :
    P.loss k x ≤ majorant (P.increment w) k x :=
  (P.chain x).wordLoss_le_majorant hw k (P.field x)

variable {P} {μ : Measure Ω} {ρ B w : ℕ → ℝ} {D L : ℝ}

namespace Controls

lemma density (h : P.Controls μ ρ B) (j : ℕ) : 0 ≤ ρ j := by
  cases j with
  | zero => exact h.first.density
  | succ j => exact (h.next j).density

lemma measurable_matrix (h : P.Controls μ ρ B) (n : ℕ) : StronglyMeasurable (P.matrix n) :=
  (h.next n).measurable_old

lemma field_ne_zero (h : P.Controls μ ρ B) : ∀ᵐ x ∂μ, ∀ j, P.field x j ≠ 0 := by
  refine ae_all_iff.mpr fun j => ?_
  cases j with
  | zero => exact h.first.nonzero
  | succ j => exact (h.next j).nonzero

lemma measurable_loss (h : P.Controls μ ρ B) (k : ℕ) : Measurable (P.loss k) := by
  refine Measurable.iSup fun n => Measurable.iSup fun f => ?_
  exact worst_measurable (h.measurable_matrix n) (P.matrix_hermitian n)
    (test_hermitian (f ∘ exterior k n)) (test_square _)

lemma measurable_increment (h : P.Controls μ ρ B) (hw : ∀ j, 0 < w j) (n : ℕ) :
    Measurable (P.increment w n) := by
  cases n with
  | zero => exact h.first.measurable_rise (hw 0) (hw 0)
  | succ n => exact (h.next n).measurable_rise (hw n) (hw (n+1))

variable [IsProbabilityMeasure μ]

lemma integrable_loss (h : P.Controls μ ρ B) (k : ℕ) : Integrable (P.loss k) μ :=
  Integrable.of_bound (h.measurable_loss k).aestronglyMeasurable 2
    (Eventually.of_forall fun x => (Real.norm_of_nonneg (P.loss_mem k x).1).trans_le
      (P.loss_mem k x).2)

lemma integrable_increment_sq (h : P.Controls μ ρ B) (hw : ∀ j, 0 < w j) (n : ℕ) :
    Integrable (fun x => (P.increment w n x)^2) μ :=
  Integrable.of_bound ((h.measurable_increment hw n).pow_const 2).aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (P.increment_nonneg w n x) ((P.chain x).wordStep_le_one hw n _))

theorem increment_mean (h : P.Controls μ ρ B) (hD : (Fintype.card ι : ℝ) ≤ D)
    (hw : ∀ j, 0 < w j) (hl : ∀ j, w (j+1) ≤ w j) (n : ℕ) :
    (∫ x, (P.increment w n x)^2 ∂μ) ≤ Path.rate D (ρ n) B w n := by
  have hd : (Fintype.card (States ι n) : ℝ) ≤ D * 2^(n+1) := by
    rw [states_card]
    exact mul_le_mul_of_nonneg_right hD (by positivity)
  have hρ := h.density n
  have hw' := hw n
  have ht : (∫ x, (P.increment w n x)^2 ∂μ) ≤
      4 * Real.pi * ρ n / w n * B n + 4 * Fintype.card (States ι n) * (ρ n * w n) := by
    cases n with
    | zero => exact h.first.average (hw 0) le_rfl
    | succ n => exact (h.next n).average (hw (n+1)) (hl n)
  exact ht.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) (by positivity)))

theorem loss_mean (h : P.Controls μ ρ B) (hD : (Fintype.card ι : ℝ) ≤ D)
    (hw : ∀ j, 0 < w j) (hl : ∀ j, w (j+1) ≤ w j) (k : ℕ)
    (hs : ∀ n, (∑ j ∈ Finset.Ico k (n+1), Real.sqrt (Path.rate D (ρ j) B w j)) ≤ L) :
    (∫ x, P.loss k x ∂μ) ≤ 2 * L^2 := by
  have hm := h.measurable_increment hw
  refine (integral_mono (h.integrable_loss k) (majorant_integrable hm k) (P.loss_le w hw k)).trans ?_
  exact majorant_average (P.increment_nonneg w) hm (h.integrable_increment_sq hw)
    (h.increment_mean hD hw hl) hs

theorem loss_ae (h : P.Controls μ ρ B) (hD : (Fintype.card ι : ℝ) ≤ D)
    (hw : ∀ j, 0 < w j) (hl : ∀ j, w (j+1) ≤ w j)
    (hs : Summable fun j => Real.sqrt (Path.rate D (ρ j) B w j)) :
    ∀ᵐ x ∂μ, Tendsto (fun k => P.loss k x) atTop (𝓝 0) := by
  filter_upwards [majorant_ae (P.increment_nonneg w) (h.integrable_increment_sq hw)
    (h.increment_mean hD hw hl) hs] with x hx
  exact squeeze_zero (fun k => (P.loss_mem k x).1) (fun k => P.loss_le w hw k x) hx

end Controls

/-- A deterministic bath and independent fields, with couplings still
allowed to depend measurably on all previous fields. -/
def fixed (C : Chain ι) : Process (ℕ → ℝ) ι := ⟨fun _ => C, id⟩

theorem fixed_controls {C : Chain ι} {ν : ℕ → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    (hν : ∀ j, BoundedDensity (ν j) (ρ j)) (hb : C.Moments ν B) :
    (fixed C).Controls (Measure.infinitePi ν) ρ B := by
  let μ₀ := Measure.infinitePi ν
  constructor
  · refine ⟨measurable_pi_apply 0, (hν 0).1, integrable_const (μ := μ₀) (hsSq C.V), ?_, Unit, inferInstance,
      fun _ => (), fun _ => C.H, fun _ => C.V, Kernel.const _ (ν 0), measurable_const,
      stronglyMeasurable_const, stronglyMeasurable_const, fun _ => C.herm, fun _ => C.start,
      rfl, rfl, inferInstance, Eventually.of_forall (fun _ => hν 0), ?_⟩
    · change (∫ _ : ℕ → ℝ, hsSq C.V ∂μ₀) ≤ B 0
      rw [integral_const, probReal_univ, one_smul]
      exact hb.start
    change μ₀.map (fun x => ((),x 0)) = μ₀.map (fun _ => ()) ⊗ₘ Kernel.const _ (ν 0)
    rw [Measure.compProd_const, Measure.map_const, measure_univ, one_smul, Measure.dirac_prod]
    rw [← Measure.infinitePi_map_eval ν 0]
    exact (Measure.map_map measurable_prodMk_left (measurable_pi_apply (X := fun _ : ℕ => ℝ) 0)).symm
  intro n
  have hi := hb.finite n
  have hm := hb.mean n
  rw [← take_law ν n] at hi hm
  rw [integral_map (take_measurable n).aemeasurable hi.aestronglyMeasurable] at hm
  refine ⟨measurable_pi_apply _, (hν _).1, hi.comp_measurable (take_measurable n), hm,
    Sample n, inferInstance, take n, (C.run n).H, C.W n, Kernel.const _ (ν (n+1)),
    take_measurable n, (C.run n).measurable, C.measurable n, (C.run n).herm, C.reversing n,
    rfl, rfl, inferInstance, Eventually.of_forall (fun _ => hν _), ?_⟩
  change μ₀.map (fun x => (take n x,x (n+1))) = μ₀.map (take n) ⊗ₘ Kernel.const _ (ν (n+1))
  unfold μ₀
  rw [Measure.compProd_const, take_law]
  exact take_law ν (n+1)

end Process

end Mbl.Sun.Avalanche

namespace Mbl.Sun.Sequence.Chain

open MeasureTheory Filter Avalanche
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (C : Chain ι)
    {w ρ B : ℕ → ℝ} {D L : ℝ} {ν : ℕ → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]

theorem wordIncrement_average (hD : (Fintype.card ι : ℝ) ≤ D)
    (hν : ∀ j, BoundedDensity (ν j) (ρ j)) (hb : C.Moments ν B)
    (hw : ∀ j, 0 < w j) (hl : ∀ j, w (j+1) ≤ w j) (n : ℕ) :
    Integrable (fun ω => (C.wordIncrement w n ω)^2) (Measure.infinitePi ν) ∧
    (∫ ω, (C.wordIncrement w n ω)^2 ∂Measure.infinitePi ν) ≤ Path.rate D (ρ n) B w n := by
  have h := Process.fixed_controls hν hb
  exact ⟨h.integrable_increment_sq hw n, h.increment_mean hD hw hl n⟩

/-- Arbitrary independent field laws, possibly different density bounds
and history-dependent couplings, with any nonincreasing resolutions. -/
theorem wordLoss_mean (hD : (Fintype.card ι : ℝ) ≤ D)
    (hν : ∀ j, BoundedDensity (ν j) (ρ j)) (hb : C.Moments ν B)
    (hw : ∀ j, 0 < w j) (hl : ∀ j, w (j+1) ≤ w j) (k : ℕ)
    (hs : ∀ n, (∑ j ∈ Finset.Ico k (n+1), Real.sqrt (Path.rate D (ρ j) B w j)) ≤ L) :
    (∫ ω, C.wordLoss k ω ∂Measure.infinitePi ν) ≤ 2 * L^2 :=
  (Process.fixed_controls hν hb).loss_mean hD hw hl k hs

theorem wordLoss_ae (hD : (Fintype.card ι : ℝ) ≤ D)
    (hν : ∀ j, BoundedDensity (ν j) (ρ j)) (hb : C.Moments ν B)
    (hw : ∀ j, 0 < w j) (hl : ∀ j, w (j+1) ≤ w j)
    (hs : Summable fun j => Real.sqrt (Path.rate D (ρ j) B w j)) :
    ∀ᵐ ω ∂Measure.infinitePi ν, Tendsto (fun k => C.wordLoss k ω) atTop (𝓝 0) :=
  (Process.fixed_controls hν hb).loss_ae hD hw hl hs

end Mbl.Sun.Sequence.Chain
