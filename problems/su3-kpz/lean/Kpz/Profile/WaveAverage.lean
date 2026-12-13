import Kpz.Profile.WaveProduct

/-!
# Averaging localized products

The retained vectors have a common bounded support. On this subspace each
fibre map is a fixed finite sum of continuous linear maps, so taking the
fibre amplitude commutes with the Bochner integral. This is what allows
one vector to approximate the average at all momenta.
-/
noncomputable section
open Real Matrix MeasureTheory Filter Set
open scoped Topology InnerProductSpace
namespace Kpz.Profile

open Kpz.Fibre Kpz.Setting Kpz.Rows Kpz.Transport
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
variable {X : Type*} [MeasurableSpace X] {T : X → Hs d →L[ℂ] Hs d} {b : X → ℕ}
variable {C N k : ℝ} {n : ℕ}

private def fibreWindow (d : ℕ) [NeZero d] (n : ℕ) (k : ℝ) : Hs d →L[ℂ] Hs d :=
  ∑ j ∈ Finset.Ico (-(n:ℤ)) (-(n:ℤ)+↑(2*n+1:ℕ)),
    Fibre.ph k j • (PK.comp (ShL (-j)))

private lemma fibreWindow_eq {Y : Hs d} (hY : Y ∈ HL (bufferedInterval n)) (k : ℝ) :
    fibreWindow d n k Y = fib k Y := by
  rw [fib_eq_sum k hY, fibreWindow, sum_apply]
  rfl

theorem integral_supported {μ : Measure X} {Y : X → Hs d}
    (hi : Integrable Y μ) (hs : ∀ x, Y x ∈ HL (bufferedInterval n)) :
    (∫ x, Y x ∂μ) ∈ HL (bufferedInterval n) := by
  have he := (EL (bufferedInterval n)).integral_comp_comm hi
  simp_rw [EL_of_mem (hs _)] at he
  rw [he]
  exact EL_mem _ _

theorem localAmplitude_average {μ : Measure X} {Y : X → Hs d}
    (hi : Integrable Y μ) (hs : ∀ x, Y x ∈ HL (bufferedInterval n))
    (q : Matrix (Fin d) (Fin d) ℂ) (k : ℝ) :
    Integrable (fun x => localAmplitude q (Y x) k) μ ∧
      localAmplitude q (∫ x, Y x ∂μ) k = ∫ x, localAmplitude q (Y x) k ∂μ := by
  let F := (innerSL ℂ (ev q)).comp (fibreWindow d n k)
  have hF : ∀ Z ∈ HL (bufferedInterval n), localAmplitude q Z k = (F Z).re := by
    intro Z hZ
    rw [localAmplitude, ← fibreWindow_eq hZ k]
    rfl
  have hfi := F.integrable_comp hi
  simp_rw [hF _ (hs _),hF _ (integral_supported hi hs)]
  refine ⟨hfi.re,?_⟩
  have he : (∫ x, (F (Y x)).re ∂μ) = (∫ x, F (Y x) ∂μ).re := integral_re hfi
  rw [he,F.integral_comp_comm hi]

private lemma retained_average {Y : Sample X → Hs d} {μ : Measure (Sample X)}
    [IsProbabilityMeasure μ] (hi : Integrable Y μ)
    (hs : ∀ s, Y s ∈ HL (bufferedInterval n)) {U : Set (Sample X)}
    (hu : MeasurableSet U) (hbad : μ.real U ≤ N^(-120:ℝ))
    {g : Sample X → ℝ} (hg : Integrable g μ) (hb : ∀ᵐ s ∂μ, |g s| ≤ 1)
    (hz : ∀ s ∈ U, Y s = 0)
    (he : ∀ᵐ s ∂μ, s ∉ U → |g s-localAmplitude q (Y s) k| ≤ N^(-120:ℝ)) :
    |(∫ s, g s ∂μ) - localAmplitude q (∫ s, Y s ∂μ) k| ≤ 2*N^(-120:ℝ) := by
  have hm := localAmplitude_average hi hs q k
  have hi₁ : Integrable (U.indicator fun _ => (1:ℝ)) μ := (integrable_const _).indicator hu
  have hi₂ := integrable_const (μ := μ) (N^(-120:ℝ))
  rw [hm.2,← integral_sub hg hm.1,← Real.norm_eq_abs]
  calc
    _ ≤ ∫ s, U.indicator (fun _ => (1:ℝ)) s + N^(-120:ℝ) ∂μ := by
      refine norm_integral_le_of_norm_le (hi₁.add hi₂) ?_
      filter_upwards [hb,he] with s hb' he'
      rw [Real.norm_eq_abs]
      by_cases hs' : s ∈ U
      · rw [indicator_of_mem hs',hz s hs',localAmplitude]
        have hzero : fib k (0 : Hs d) = 0 := by
          rw [← fibreWindow_eq (n := n) (Submodule.zero_mem _) k,map_zero]
        rw [hzero,inner_zero_right,Complex.zero_re,sub_zero]
        exact hb'.trans (le_add_of_nonneg_right (measureReal_nonneg.trans hbad))
      · rw [indicator_of_notMem hs',zero_add]
        exact he' hs'
    _ ≤ _ := by
      rw [integral_add hi₁ hi₂, integral_indicator_const _ hu,smul_eq_mul,integral_const,
        probReal_univ,one_smul]
      linarith

/-- An approximate vector common to every momentum, with the discarded
lists charged at their probability. The function g is any measurable
representative of the scalar product in the momentum fibre. -/
theorem BufferedRows.average (h : BufferedRows T b C N)
    (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) (hC : 0 < C)
    (hn : 1 ≤ N) (hl : 1 ≤ log (2*N)) (hc : 18*C ≤ N) (hn' : (n:ℝ) ≤ N^3)
    {μ : Measure (Sample X)} [IsProbabilityMeasure μ]
    (hbad : μ.real {s | n < bufferSum b s} ≤ N^(-120:ℝ)) :
    ∃ Y : Hs d, Y ∈ HL (bufferedInterval n) ∧
      ∀ (k : ℝ) (g : Sample X → ℝ), Integrable g μ → (∀ᵐ s ∂μ, |g s| ≤ 1) →
        (∀ᵐ s ∂μ, g s = (⟪fibK k (ev q),fibrePrefix q T k s.1 s.2⟫_ℂ).re) →
        |(∫ s, g s ∂μ) - localAmplitude q Y k| ≤ 2*N^(-120:ℝ) := by
  let U := {s | n < bufferSum b s}
  have hu : MeasurableSet U := measurableSet_lt measurable_const (measurable_bufferSum h.length)
  let Z := Uᶜ.indicator (Function.uncurry (localizedPrefix q T b))
  have hZ : ∀ s ∈ U, Z s = 0 := fun s hs => indicator_of_notMem (notMem_compl_iff.mpr hs) _
  have hZ' : ∀ s ∉ U, Z s = localizedPrefix q T b s.1 s.2 :=
    fun s hs => indicator_of_mem (show s ∈ Uᶜ from hs) _
  have hb : ∀ s ∉ U, bufferSum b s ≤ n := fun _ hs => le_of_not_gt hs
  have hi : Integrable Z μ := by
    refine (integrable_const (1:ℝ)).mono' ((h.localized_measurable q).indicator hu.compl).aestronglyMeasurable
      (.of_forall fun s => ?_)
    by_cases hs : s ∈ U
    · rw [hZ _ hs,norm_zero]
      exact zero_le_one
    · rw [hZ' _ hs]
      exact (h.localized_state hH h0 htr s.1 s.2).2.2
  have hs : ∀ s, Z s ∈ HL (bufferedInterval n) := by
    intro s
    by_cases he : s ∈ U
    · rw [hZ _ he]
      exact Submodule.zero_mem _
    rw [hZ' _ he]
    exact HL_mono (bufferedInterval_mono (hb s he)) (h.localized_state hH h0 htr s.1 s.2).1
  refine ⟨_,integral_supported hi hs,fun k g hg hg' he =>
    retained_average hi hs hu hbad hg hg' hZ ?_⟩
  filter_upwards [he] with s hs' hv
  rw [hs',hZ' _ hv]
  exact h.amplitude_error hH h0 htr hC hn hl hc s
    (le_trans (by exact_mod_cast hb s hv) hn') k

end Kpz.Profile
