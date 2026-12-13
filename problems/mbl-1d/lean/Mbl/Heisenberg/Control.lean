module

public import Mbl.Heisenberg.SpatialBound
public import Mbl.Heisenberg.Wall
public import Mbl.Heisenberg.Thermal.Trace
public import Mbl.Heisenberg.Thermal.Limit

/-!
# Transport and memory from insulating intervals
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open MeasureTheory Filter Finset
open scoped Topology

variable {W b g C ζ β : ℝ} {l₀ : ℕ}

/-- The random prefactor has an exponential moment with respect to the
product distribution of the fields. -/
def ExpMoment (K : (ℤ → ℝ) → ℝ) : Prop :=
  Measurable K ∧ (∀ ω, 0 < K ω) ∧
    ∃ a : ℝ, 0 < a ∧ Integrable (fun ω => Real.exp (a * K ω)) disorder

theorem TailBound.scale {Y : (ℤ → ℝ) → ℕ} (h : TailBound Y) {D : ℝ} (hD : 0 < D) :
    ExpMoment (fun ω => D * (1 + (Y ω:ℝ))) := by
  refine ⟨(measurable_from_nat (f := fun n : ℕ => D*(1+(n:ℝ)))).comp h.1,
    fun ω => by positivity, 1/(2*D), by positivity, ?_⟩
  convert h.moment.const_mul (Real.exp (1/2)) using 1
  funext ω
  rw [← Real.exp_add]
  congr 1
  field_simp

/-- For each initial position a single prefactor suffices for all times
and all open intervals through the cut, including the infinite line. -/
def WallControl (W ζ : ℝ) : Prop :=
  ∀ x : ℤ, ∃ K : (ℤ → ℝ) → ℝ, ExpMoment K ∧
    ∀ᵐ ω ∂disorder, ∀ t : ℝ, WallBound W ω x t (K ω * (1+|t|)^ζ)

theorem IntervalBounds.wall_control (h : IntervalBounds W b g C l₀) (hl : 0 < l₀)
    (hb : 0 < b) (hg : 0 < g) (hC : 0 ≤ C) (hz : b/(g+b) < ζ) :
    WallControl W ζ := by
  intro x
  obtain ⟨Y,hY,hs⟩ := h.near hb hC hl x
  obtain ⟨D,hD,hsel⟩ := Mbl.Limits.CutScale.select hg hb
    (show 0 ≤ Real.exp 1*C by positivity) hz l₀
  refine ⟨_, hY.scale hD, ?_⟩
  filter_upwards [hs] with ω hω
  intro t
  obtain ⟨l,hl',ht⟩ := hsel (d := fun l => (Y ω:ℝ) * (l:ℝ)^2 * Real.exp (b*l))
    (Y := Y ω) (by positivity) (fun _ _ => le_rfl) t
  exact wall_of_near (hω l hl') (by linarith)

/-- Connected spin autocorrelation in the Gibbs state. -/
def thermalCorr (W : ℝ) (ω : ℤ → ℝ) (β t : ℝ) : ℝ :=
  limUnder atTop (fun Λ => Thermal.finite Λ W ω β t)

theorem thermalCorr_limit (W β : ℝ) :
    ∀ᵐ ω ∂disorder, ∀ t, Tendsto (fun Λ => Thermal.finite Λ W ω β t) atTop
      (𝓝 (thermalCorr W ω β t)) :=
  fields_bounded.mono fun _ hω => Thermal.finite_tendsto W β zero_le_one hω

theorem thermalCorr_zero (W : ℝ) (ω : ℤ → ℝ) (t : ℝ) :
    thermalCorr W ω 0 t = lineCorr W ω 0 0 t := by
  unfold thermalCorr
  simp only [Thermal.finite_zero]
  exact (finiteCorr_tendsto W ω 0 0 t).limUnder_eq

/-- The thermodynamic limit is taken before the time average. The
strictly positive constant may depend on the fields. -/
def MemoryBound (W β ζ : ℝ) : Prop :=
  ∀ᵐ ω ∂disorder, ∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, 1 ≤ T →
    B * T^(-ζ) ≤ Mbl.Counting.triangular (thermalCorr W ω β) T

/-- A static response estimate for two distant charge corrections. -/
def ThermalInput (W β : ℝ) : Prop := ∀ᵐ ω ∂disorder, Thermal.CutOverlap W ω β

theorem thermalInput_zero (W : ℝ) : ThermalInput W 0 :=
  Eventually.of_forall (Thermal.overlap_zero W)

theorem IntervalBounds.memory (h : IntervalBounds W b g C l₀) (hl : 0 < l₀)
    (hb : 0 < b) (hg : 0 < g+1) (hz : 2*b/(g+1) < ζ) (ht : ThermalInput W β) :
    MemoryBound W β ζ := by
  filter_upwards [h.paired hb hl, ht, thermalCorr_limit W β] with ω hp ho hc
  exact Thermal.memory_of_pair (fun t => (hc t).comp box_tendsto) hb hg hz hp ho

/-- Each insulating interval costs exp(−b l) in probability and
suppresses the current to C exp(−(g+1) l). A common exponent for the
three experiments follows from the ratio of rates. -/
def HasIntervals (W ζ : ℝ) : Prop :=
  ∃ (b g C : ℝ) (l₀ : ℕ), 0 < l₀ ∧ 0 < b ∧ 0 < g ∧ 0 ≤ C ∧
    3*b/g < ζ ∧ IntervalBounds W b g C l₀

theorem HasIntervals.bounds (h : HasIntervals W ζ) :
    SpreadingBound W ζ ∧ WallControl W ζ ∧ MemoryBound W 0 ζ ∧
      ∀ β : ℝ, ThermalInput W β → MemoryBound W β ζ := by
  obtain ⟨b,g,C,l₀,hl,hb,hg,hC,hz,h⟩ := h
  have hs := lt_of_le_of_lt (div_le_div_of_nonneg_left
    (by positivity) hg (le_add_of_nonneg_right hb.le)) hz
  have hw : b/(g+b) < ζ := lt_trans
    ((div_lt_div_iff_of_pos_right (by positivity : 0 < g+b)).mpr (by linarith)) hs
  have hm : 2*b/(g+1) < ζ := lt_of_le_of_lt
    ((div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*b) hg (by linarith : g ≤ g+1)).trans
     ((div_le_div_iff_of_pos_right hg).mpr (by linarith : 2*b ≤ 3*b))) hz
  exact ⟨h.spreading hl hb hg hC hs, h.wall_control hl hb hg hC hw,
    h.memory hl hb (by positivity) hm (thermalInput_zero W),
    fun _ ht => h.memory hl hb (by positivity) hm ht⟩

end Mbl.Heisenberg
