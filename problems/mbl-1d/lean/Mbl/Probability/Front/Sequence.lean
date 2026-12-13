module

public import Mbl.Probability.Front.Height
public import Mbl.LateTime.PairGap
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Nested intervals for unbounded longitudinal fields

A deterministic pair of endpoints has an exceptional probability
for its spectral test on the event of bounded interior fields.
The conclusion selects endpoints depending on the whole sample
and imposes all boundary choices at the same time.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Real

namespace Mbl.Probability.Front

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h : ℤ → Ω → ℝ} {p K d C c : ℝ}

def height (x : ℝ) := log (log (3 + |x|))

lemma height_measurable : Measurable height :=
  Real.measurable_log.comp (Real.measurable_log.comp
    ((continuous_const (y := (3:ℝ))).add continuous_abs).measurable)

lemma field_le {x v : ℝ} (hx : height x ≤ v) : |x| ≤ exp (exp v) := by
  have hh := (log_le_iff_le_exp (log_pos (by linarith [abs_nonneg x] : 1 < 3 + |x|))).mp hx
  have he := (log_le_iff_le_exp (by positivity : 0 < 3 + |x|)).mp hh
  linarith

def fields (h : ℤ → Ω → ℝ) (i : ℤ) (ω : Ω) := height (h i ω)

def PowerTail (h : ℤ → Ω → ℝ) (μ : Measure Ω) (p C c : ℝ) : Prop :=
  ∀ᶠ u : ℝ in atTop, ∀ i, c * u^(-p) ≤ μ.real {ω | u < height (h i ω)} ∧
                              μ.real {ω | u < height (h i ω)} ≤ C * u^(-p)

theorem PowerTail.law (ht : PowerTail h μ p C c) (hh : ∀ i, Measurable (h i))
    (hi : iIndepFun h μ) (hp : 0 < p) (hC : 0 ≤ C) (hc : 0 < c) :
    TrialLaw (fun i => MeasurableSpace.comap (fields h i) inferInstance) μ radius
      (low (fields h) p) (high (fields h) p) C (c * (8:ℝ)^(-p)) :=
  height_law (fun i => height_measurable.comp (hh i))
    (hi.comp (fun _ => height) (fun _ => height_measurable)) hp hC hc ht

omit [MeasurableSpace Ω] in
theorem Records.field_bound {ω : Ω} {m : ℕ} {l r : ℤ}
    (hs : Records radius (low (fields h) p) (high (fields h) p) ω m l r) :
    ∀ i : ℤ, l < i → i < r → |h i ω| ≤ exp (exp (level p m)) := by
  intro i h₁ h₂
  have ht := hs.separating
  have hb : |i| ≤ 2*(radius m : ℤ) := by
    rw [abs_le]
    have hl := ht.left
    have hr := ht.right
    omega
  exact field_le (ht.ordinary i hb h₁.ne' h₂.ne)

theorem frontrecords (hh : ∀ i, Measurable (h i)) (hi : iIndepFun h μ)
    (hp : 0 < p) (hC : 0 ≤ C) (hc : 0 < c) (ht : PowerTail h μ p C c) :
    ∀ᵐ ω ∂μ, ∃ (k : ℕ → ℕ) (l r : ℕ → ℤ), StrictMono k ∧
      Mbl.Front.Scales (fun j => (radius (k j) : ℝ)) ∧
      (∀ j, 4*radius (k j) < radius (k (j+1)) ∧
        Separating (low (fields h) p) (high (fields h) p) ω (k j) (l j) (r j)) :=
  (ht.law hh hi hp hC hc).nested_without_tests

/-- The indexing set for the energies may depend on both endpoints.
No independence of the boundary data from the choice of interval
is needed. -/
theorem frontsequence {κ : Type*} {ι : ℤ → ℤ → Type*}
    {E : ∀ l r, Ω → κ → ι l r → ℝ}
    (hh : ∀ i, Measurable (h i)) (hi : iIndepFun h μ)
    (hp : 0 < p) (hC : 0 ≤ C) (hc : 0 < c) (ht : PowerTail h μ p C c)
    (hK : 0 ≤ K) (hd : 0 < d)
    (hgap : ∀ᶠ m in atTop, ∀ l ∈ leftSites (radius m), ∀ r ∈ rightSites (radius m),
      μ.real {ω | (∀ i : ℤ, l < i → i < r → |h i ω| ≤ exp (exp (level p m))) ∧
        ¬ ∀ a, LateTime.PairGap (E l r ω a) (exp (-exp (2*level p m)))} ≤
          K * exp (-exp (d*level p m))) :
    ∀ᵐ ω ∂μ, ∃ (k : ℕ → ℕ) (l r : ℕ → ℤ), StrictMono k ∧
      Mbl.Front.Scales (fun j => (radius (k j) : ℝ)) ∧
      (∀ j, 4*radius (k j) < radius (k (j+1)) ∧
        Separating (low (fields h) p) (high (fields h) p) ω (k j) (l j) (r j) ∧
        ∀ a, LateTime.PairGap (E (l j) (r j) ω a) (exp (-exp (2*level p (k j))))) := by
  let P := fun ω m l r => ∀ a, LateTime.PairGap (E l r ω a) (exp (-exp (2*level p m)))
  apply (ht.law hh hi hp hC hc).nested (P := P) (summable_test_cost hp hK hd)
  filter_upwards [hgap] with m hm
  intro l hl r hr
  refine le_trans ?_ (hm l hl r hr)
  refine measureReal_mono ?_ (measure_ne_top μ _)
  intro ω hω
  exact ⟨hω.1.field_bound,hω.2⟩

end Mbl.Probability.Front
