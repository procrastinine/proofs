module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Thermal fluctuations after fixing the end paths

The observable on a block and its conditional mean are functions on path
space. The estimates work on arbitrary finite measure spaces. In particular
the path space need not be discrete. A changed preparation can have an
unbounded density relative to the original one. Only moments are used.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Discrimination


open MeasureTheory

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ ν : Measure Ω} {f g u v : Ω → ℝ}

def pair (μ : Measure Ω) (f g : Ω → ℝ) : ℝ := ∫ x, f x * g x ∂μ

def fluct (μ : Measure Ω) (m : MeasurableSpace Ω) (f : Ω → ℝ) : Ω → ℝ :=
  f - μ[f | m]

theorem pair_nonneg (μ : Measure Ω) (f : Ω → ℝ) : 0 ≤ pair μ f f :=
  integral_nonneg fun _ => mul_self_nonneg _

theorem pair_comm (μ : Measure Ω) (f g : Ω → ℝ) : pair μ f g = pair μ g f := by
  simp only [pair, mul_comm]

theorem pair_sub (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hu : MemLp u 2 μ) :
    pair μ (f-g) u = pair μ f u - pair μ g u := by
  simp only [pair, Pi.sub_apply, sub_mul]
  exact integral_sub (hf.integrable_mul hu) (hg.integrable_mul hu)

theorem pair_sum {ι : Type*} (s : Finset ι) {F : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, MemLp (F i) 2 μ) (hu : MemLp u 2 μ) :
    pair μ (fun x => ∑ i ∈ s, F i x) u = ∑ i ∈ s, pair μ (F i) u := by
  simp only [pair, sum_mul]
  apply integral_finsetSum
  exact fun i hi => (hf i hi).integrable_mul hu

theorem pair_toLp (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = pair μ f g := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy, Real.inner_apply]

theorem pair_cauchy (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    pair μ f g ^ 2 ≤ pair μ f f * pair μ g g := by
  simpa only [pair_toLp, sq] using real_inner_mul_inner_self_le (hf.toLp f) (hg.toLp g)

theorem fluct_mem (m : MeasurableSpace Ω) (hf : MemLp f 2 μ) :
    MemLp (fluct μ m f) 2 μ :=
  hf.sub (hf.condExp (by norm_num))

theorem fluct_orthogonal [IsFiniteMeasure μ] (hm : m ≤ mΩ) (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) (hmg : StronglyMeasurable[m] g) :
    pair μ (fluct μ m f) g = 0 := by
  rw [fluct, pair_sub hf (hf.condExp (by norm_num)) hg, sub_eq_zero]
  have he := integral_condExp (μ := μ) (f := f * g) hm
  exact he.symm.trans (integral_congr_ae (condExp_mul_of_stronglyMeasurable_right hmg
    (hf.integrable_mul hg) (hf.integrable (by norm_num))))

theorem fluct_total [IsFiniteMeasure μ] (hm : m ≤ mΩ) (hf : MemLp f 2 μ)
    (hu : MemLp u 2 μ) (hmu : StronglyMeasurable[m] (u - f)) :
    pair μ (fluct μ m f) u = pair μ (fluct μ m f) (fluct μ m f) := by
  have hv := fluct_mem m hf
  have hh : StronglyMeasurable[m] (u - fluct μ m f) := by
    rw [fluct, sub_sub_eq_add_sub, add_sub_right_comm]
    exact hmu.add stronglyMeasurable_condExp
  have h := fluct_orthogonal hm hf (hu.sub hv) hh
  rw [pair_comm, pair_sub hu hv hv, sub_eq_zero] at h
  exact (pair_comm _ _ _).trans h

/-- Conditioning minimizes the mean squared prediction error. -/
theorem prediction [IsFiniteMeasure μ] (hm : m ≤ mΩ) (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) (hmg : StronglyMeasurable[m] g) :
    pair μ (fluct μ m f) (fluct μ m f) ≤ pair μ (f-g) (f-g) := by
  have ht := fluct_total hm hf (hf.sub hg)
    (by rw [sub_right_comm, sub_self, zero_sub]; exact hmg.neg)
  have h := pair_cauchy (fluct_mem m hf) (hf.sub hg)
  rw [ht] at h
  by_cases he : pair μ (fluct μ m f) (fluct μ m f) = 0
  · rw [he]
    exact pair_nonneg _ _
  apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne (pair_nonneg _ _) (Ne.symm he))).mp
  exact (sq _).symm.le.trans h

theorem fluct_formula [IsFiniteMeasure μ] (hm : m ≤ mΩ) (hf : MemLp f 2 μ) :
    pair μ (fluct μ m f) (fluct μ m f) =
      pair μ f f - pair μ μ[f | m] μ[f | m] := by
  have ht := fluct_total hm hf hf (by rw [sub_self]; exact stronglyMeasurable_zero)
  have hg : MemLp μ[f | m] 2 μ := hf.condExp (by norm_num)
  have hz := fluct_orthogonal hm hf hg stronglyMeasurable_condExp
  rw [fluct, pair_sub hf hg hg, sub_eq_zero] at hz
  rw [← ht, fluct, pair_sub hf hg hf, pair_comm μ μ[f | m] f, hz]


/-- For changing the law it suffices to know the density on the observed block.
The zero sets of the reference and tilted fluctuations may differ. -/
theorem tilted_error {d q : Ω → ℝ} {w C : ℝ} (hw : 0 ≤ w) (hC : 0 ≤ C)
    (hq : MemLp q 2 μ) (hqd : MemLp (q*d) 2 μ)
    (hq₂ : MemLp (q*q) 2 μ) (hd₂ : MemLp (d*d) 2 μ)
    (h4 : pair μ (q*q) (q*q) ≤ C * w^2)
    (hd : pair μ (d*d) (d*d) ≤ C)
    (hchange : pair ν q q = pair μ q (q*d)) :
    pair ν q q ^ 2 ≤ pair μ q q * (C * w) := by
  have hh : pair μ (q*d) (q*d) = pair μ (q*q) (d*d) := by
    simp only [pair, Pi.mul_apply, mul_mul_mul_comm]
  have hu : pair μ (q*d) (q*d) ≤ C * w := by
    rw [hh]
    have hc := (pair_cauchy hq₂ hd₂).trans
      (mul_le_mul h4 hd (pair_nonneg _ _) (by positivity))
    have ht : pair μ (q*q) (d*d) ^ 2 ≤ (C*w)^2 := hc.trans_eq (by ring)
    exact le_of_sq_le_sq ht (by positivity)
  rw [hchange]
  exact (pair_cauchy hq hqd).trans (mul_le_mul_of_nonneg_left hu (pair_nonneg _ _))

/-- All the bounds needed on one block. The observable has been centred in
the reference state. Moment bounds concern the new preparation. -/
structure Block (μ ν : Measure Ω) (m : MeasurableSpace Ω) (f d : Ω → ℝ)
    (w b c C : ℝ) : Prop where
  subspace : m ≤ mΩ
  natWeight : 0 ≤ w
  localRef : MemLp f 2 ν
  localTilt : MemLp f 2 μ
  predictionTilt : MemLp μ[f | m] 2 ν
  susceptibility : c * w ≤ pair ν f f
  boundary : pair ν ν[f | m] ν[f | m] ≤ b
  product : MemLp (fluct μ m f * d) 2 μ
  fourthFinite : MemLp (fluct μ m f * fluct μ m f) 2 μ
  densityFinite : MemLp (d*d) 2 μ
  fourth : pair μ (fluct μ m f * fluct μ m f) (fluct μ m f * fluct μ m f) ≤ C*w^2
  density : pair μ (d*d) (d*d) ≤ C
  marginal : pair ν (fluct μ m f) (fluct μ m f) = pair μ (fluct μ m f) (fluct μ m f * d)

/-- A change of measure preserves the part of the fluctuation invisible to
the ends, up to loss of a square. The estimate does not divide by a possibly
vanishing weight. -/
theorem Block.reweight [IsFiniteMeasure ν] {w b c C : ℝ}
    (h : Block μ ν m f g w b c C) (hC : 0 ≤ C) :
    c*w - b ≤ Real.sqrt (pair μ (fluct μ m f) (fluct μ m f)) * Real.sqrt (C*w) := by
  have hq := fluct_mem m h.localTilt
  have h1 := prediction h.subspace h.localRef h.predictionTilt stronglyMeasurable_condExp
  rw [fluct_formula h.subspace h.localRef] at h1
  refine ((sub_le_sub h.susceptibility h.boundary).trans h1).trans ?_
  rw [← Real.sqrt_mul (pair_nonneg _ _)]
  exact Real.le_sqrt_of_sq_le (tilted_error h.natWeight hC hq h.product
    h.fourthFinite h.densityFinite h.fourth h.density h.marginal)

end Quench.Discrimination
end
