import Kpz.Profile.ScatterGaugeSampled
import Kpz.Profile.ScatterSubgraph

/-!
# Superposition of two signed mark laws

A boolean label remembers which width supplied a mark. The merged
intensity counts both signs separately, so that opposite contributions
cancel in the phase while their nonnegative losses add.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge
open Scatter Cut

variable {X Ω Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {a b : FiniteMeasure X} {N R D E : ℝ}

def pair (f g : X → Y) (p : Bool × X) : Y :=
  if p.1 then f p.2 else g p.2

def tags (A B : Set X) : Set (Bool × X) := {p | pair (· ∈ A) (· ∈ B) p}

lemma measurable_pair [MeasurableSpace Y] {f g : X → Y} (hf : Measurable f)
    (hg : Measurable g) : Measurable (pair f g) :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    (hf.comp measurable_snd) (hg.comp measurable_snd)

lemma measurable_tags {A B : Set X} (ha : MeasurableSet A)
    (hb : MeasurableSet B) : MeasurableSet (tags A B) := by
  have he : tags A B = ({true} ×ˢ A) ∪ ({false} ×ˢ B) := by
    ext ⟨b,x⟩
    cases b <;> simp [tags,pair]
  rw [he]
  exact ((measurableSet_singleton _).prod ha).union ((measurableSet_singleton _).prod hb)

lemma pair_comp (f g : X → Y) {T : Type*} (h : Y → T) :
    (fun x => h (pair f g x)) = pair (fun x => h (f x)) (fun x => h (g x)) := by
  funext ⟨b,x⟩
  cases b <;> rfl

lemma pair_unit {f g : X → ℂ} (hf : ∀ x, ‖f x‖ = 1) (hg : ∀ x, ‖g x‖ = 1) :
    ∀ x, ‖pair f g x‖ = 1 := by
  rintro ⟨b,x⟩
  cases b
  · exact hg x
  · exact hf x

def merge (a b : FiniteMeasure X) : FiniteMeasure (Bool × X) :=
  a.map (Prod.mk true) + b.map (Prod.mk false)

variable [Nonempty X]

lemma merge_measure (a b : FiniteMeasure X) {S : Set (Bool × X)} (hs : MeasurableSet S) :
    ((merge a b).mass:ℝ)*((merge a b).normalize : Measure (Bool × X)).real S =
    (a.mass:ℝ)*(a.normalize : Measure X).real (Prod.mk true ⁻¹' S) +
      (b.mass:ℝ)*(b.normalize : Measure X).real (Prod.mk false ⁻¹' S) := by
  rw [mass_normalize_real,mass_normalize_real,mass_normalize_real]
  change ((a:Measure X).map (Prod.mk true) + (b:Measure X).map (Prod.mk false)).real S = _
  rw [measureReal_add_apply]
  simp only [measureReal_def,Measure.map_apply measurable_prodMk_left hs]

lemma merge_mass (a b : FiniteMeasure X) :
    ((merge a b).mass:ℝ) = (a.mass:ℝ) + (b.mass:ℝ) := by
  simpa using merge_measure a b MeasurableSet.univ

lemma merge_bounds {u v : X → ℝ} {U V : Set X}
    (ha : MarkBounds a.mass a.normalize u U N R D)
    (hb : MarkBounds b.mass b.normalize v V N R E) :
    MarkBounds (merge a b).mass (merge a b).normalize (pair u v) (tags U V) N R (D+E) := by
  have hm := measurable_pair ha.rapidity hb.rapidity
  have hw := measurable_tags ha.unmatched hb.unmatched
  refine ⟨hm,hw,?_,?_,?_,?_⟩
  · rw [merge_mass]
    exact add_le_add ha.count_le hb.count_le
  · rw [merge_measure _ _ hw,add_div]
    exact add_le_add ha.unmatched_le hb.unmatched_le
  · rw [merge_measure _ _ (measurableSet_lt measurable_const hm.abs),add_div]
    exact add_le_add ha.large_le hb.large_le
  · intro z
    have hs : MeasurableSet {x | |z-pair u v x| < 1/R} :=
      measurableSet_lt (measurable_const.sub hm).abs measurable_const
    rw [merge_measure _ _ hs,add_div]
    exact add_le_add (ha.interval_le z) (hb.interval_le z)

lemma weighted_integral (a : FiniteMeasure X) (f : X → ℂ) :
    (a.mass:ℂ)*(∫ x, f x ∂(a.normalize:Measure X)) = (∫ x, f x ∂(a:Measure X)) := by
  rw [mass_normalize a,integral_smul_nnreal_measure]
  exact Complex.real_smul.symm

lemma merge_integral (a b : FiniteMeasure X) {f g : X → ℂ} (hf : Measurable f)
    (hg : Measurable g) (hf₁ : ∀ x, ‖f x‖ = 1) (hg₁ : ∀ x, ‖g x‖ = 1) :
    ((merge a b).mass:ℂ)*(∫ x, pair f g x ∂((merge a b).normalize:Measure (Bool × X))) =
    (a.mass:ℂ)*(∫ x, f x ∂(a.normalize:Measure X)) +
    (b.mass:ℂ)*(∫ x, g x ∂(b.normalize:Measure X)) := by
  rw [weighted_integral,weighted_integral,weighted_integral]
  have hm := measurable_pair hf hg
  have hi (μ : Measure (Bool × X)) [IsFiniteMeasure μ] : Integrable (pair f g) μ :=
    (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
      (.of_forall fun x => (pair_unit hf₁ hg₁ x).le)
  change (∫ x, pair f g x ∂((a:Measure X).map (Prod.mk true) +
    (b:Measure X).map (Prod.mk false))) = _
  rw [integral_add_measure (hi _) (hi _),
    integral_map measurable_prodMk_left.aemeasurable hm.aestronglyMeasurable,
    integral_map measurable_prodMk_left.aemeasurable hm.aestronglyMeasurable]
  rfl

theorem merge_product (a b : FiniteMeasure X) {F G : ℝ × Ω → X → ℂ}
    (hf : Measurable (Function.uncurry F)) (hg : Measurable (Function.uncurry G))
    (hf₁ : ∀ p x, ‖F p x‖ = 1) (hg₁ : ∀ p x, ‖G p x‖ = 1) (p : ℝ × Ω) :
    meanProduct (merge a b).mass (merge a b).normalize (fun q => pair (F q) (G q)) p =
      meanProduct a.mass a.normalize F p * meanProduct b.mass b.normalize G p := by
  have h₁ : Measurable (F p) := hf.comp measurable_prodMk_left
  have h₂ : Measurable (G p) := hg.comp measurable_prodMk_left
  unfold meanProduct
  rw [poisson_product _ _ (measurable_pair h₁ h₂) (pair_unit (hf₁ p) (hg₁ p)),
    poisson_product _ _ h₁ (hf₁ p),poisson_product _ _ h₂ (hg₁ p),
    ←Complex.exp_add,mul_sub,merge_integral a b h₁ h₂ (hf₁ p) (hg₁ p),
    merge_mass,Complex.ofReal_add]
  congr 1
  ring

end Kpz.Profile.Gauge
