import Kpz.Profile.WaveRows
import Kpz.Profile.WavePoisson

/-!
# The compact approximation from rapidity weights and spectral estimates

The marked intensities need only a fifth-power density bound and support
in the prescribed window. The maximum and the mean of the total buffer
are then consequences of the row estimate and the density bound.
-/
noncomputable section
open Matrix MeasureTheory Filter Real
open scoped NNReal
namespace Kpz.Profile

open Kpz.Fibre Kpz.Setting Kpz.Rows Kpz.Transport
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {R : RowOperators d} {α A C N k : ℝ}

lemma TruncationBounds.increase {μ : Measure Ω} {w a u v e : Ω → ℝ}
    (h : TruncationBounds q α A N k μ w a u v e) (hac : A ≤ C)
    (hn : 1 ≤ N) (hl : 1 ≤ log (2*N)) :
    TruncationBounds q α C N k μ w a u v e where
  measurable := h.measurable
  marginal := h.marginal
  first := h.first
  first_le := h.first_le.trans (by gcongr)
  wide := h.wide
  wide_le := h.wide_le.trans (by gcongr)
  second := h.second
  second_le := h.second_le.trans (by gcongr)
  tail := h.tail
  tail_le := h.tail_le.trans (by gcongr)
  loss := h.loss
  loss_le := h.loss_le.trans (by gcongr)

lemma LocalSpectrum.increase {μ : Measure Ω} {F : Ω → X → ℂ} {r : ℝ≥0}
    {ν : Measure X} [IsProbabilityMeasure ν] {T : X → Hs d →L[ℂ] Hs d}
    (h : LocalSpectrum q T r ν α A N k μ F) (hac : A ≤ C)
    (hn : 1 ≤ N) (hl : 1 ≤ log (2*N)) :
    LocalSpectrum q T r ν α C N k μ F := by
  refine ⟨h.measurable,h.unit,h.products,?_⟩
  obtain ⟨w,a,u,ht⟩ := h.moments
  exact ⟨w,a,u,ht.increase hac hn hl⟩

/-- A finite marked distribution for the narrow-width approximation.
The encoding of a mark can include a sign or additional coordinates. -/
structure SignedDistribution (X : Type*) [MeasurableSpace X] (d : ℕ) (α A N : ℝ) where
  r : ℝ≥0
  ν : ProbabilityMeasure X
  i : X → RowIndex d × Bool
  v : X → ℝ
  index : Measurable i
  rapidity : Measurable v
  widths : ∀ x, N^(1-α) ≤ ((i x).1.2+1:ℕ)+1 ∧ (((i x).1.2+1:ℕ):ℝ)+1 ≤ 3*N^(1-α)
  cutoff : ∀ x, |v x| ≤ N^(1-α/3)
  intensity : CutoffIntensity r ν v A (N^(1-α)) (N^(1-α/3)) N

/-- The spectral comparison is needed only near zero momentum. -/
structure RealProductData (X Ω : Type*) [MeasurableSpace X] [MeasurableSpace Ω]
    {d : ℕ} [NeZero d] (q : Matrix (Fin d) (Fin d) ℂ) (R : RowOperators d) (α A N : ℝ)
    extends SignedDistribution X d α A N where
  spectral : ∀ᵐ k : ℝ, |k| ≤ N^(-2+1/10:ℝ) → ∃ (μ : ProbabilityMeasure Ω) (F : Ω → X → ℂ),
    LocalSpectrum q (fun x => orientedRow R (i x) (v x)) r ν α A N k μ F

def RealProducts (X Ω : Type*) [MeasurableSpace X] [MeasurableSpace Ω]
    {d : ℕ} [NeZero d] (q : Matrix (Fin d) (Fin d) ℂ) (R : RowOperators d) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1/100 → ∃ A : ℝ, 1 ≤ A ∧ RealRows R A ∧
    ∀ᶠ N : ℝ in atTop, Nonempty (RealProductData X Ω q R α A N)

theorem RealProducts.localProducts (h : RealProducts X Ω q R) : LocalProducts X Ω q := by
  intro α ha ha'
  obtain ⟨A,hA,hR,h⟩ := h α ha ha'
  have hC := budgetConstant_ge hA
  refine ⟨budgetConstant A,hA.trans hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (exp 1),eventually_ge_atTop (1:ℝ)] with N hN hl hn
  obtain ⟨w⟩ := hN
  have he : 1 ≤ log (2*N) := (le_log_iff_exp_le (by positivity)).mpr (by linarith)
  have hm : 1 ≤ N^(1-α) := Real.one_le_rpow hn (by linarith)
  have hmu : N^(1-α) ≤ N^(1-α/3) := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hu : N^(1-α/3) ≤ N := Real.rpow_le_self_of_one_le hn (by linarith)
  refine ⟨⟨w.r,w.ν,fun x => orientedRow R (w.i x) (w.v x),
    fun x => rowBudget A (N^(1-α)) N (w.v x),
    hR.buffered hA hm (hmu.trans hu) he w.index w.rapidity w.widths,
    fun x => rowBudget_single hA hm he (w.cutoff x) hmu hn rfl rfl,
    w.intensity.rowBudget_mean hA hm he w.rapidity w.cutoff hmu hu rfl,?_⟩⟩
  filter_upwards [w.spectral] with k hk
  intro hk'
  obtain ⟨μ,F,hF⟩ := hk hk'
  exact ⟨μ,F,hF.increase hC hn he⟩

end Kpz.Profile
