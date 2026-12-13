module

public import Kpz.Profile.WaveSquareCompactLaw
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Probability.Independence.Basic

/-!
# Independent incoming data

A weak limit preserves independence between the two incoming edges.
Consequently the two separate families of compact moments already
determine the joint law of the square.
-/

@[expose] public section

noncomputable section

open Matrix Set Metric Filter MeasureTheory ProbabilityTheory
open scoped Topology ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk

lemma independent_limit {X Y : Type} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [TopologicalSpace.MetrizableSpace Y]
    {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    {f g : X → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ j, IndepFun f g (μ j)) (ht : Tendsto μ atTop (𝓝 ν)) :
    IndepFun f g ν := by
  let F : ProbabilityMeasure X → ProbabilityMeasure (Y × Y) :=
    fun ρ => ρ.map (fun x => (f x,g x))
  let G : ProbabilityMeasure X → ProbabilityMeasure (Y × Y) :=
    fun ρ => (ρ.map f).prod (ρ.map g)
  have he (ρ : ProbabilityMeasure X) : IndepFun f g ρ ↔ F ρ = G ρ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
    exact (ProbabilityMeasure.toMeasure_injective.eq_iff (a := F ρ) (b := G ρ))
  have hF : Continuous F := ProbabilityMeasure.continuous_map (hf.prodMk hg)
  have hG : Continuous G := ProbabilityMeasure.continuous_prod.comp
    ((ProbabilityMeasure.continuous_map hf).prodMk (ProbabilityMeasure.continuous_map hg))
  exact (he _).mpr ((isClosed_eq hF hG).mem_of_tendsto ht
    (.of_forall fun j => (he _).mp (h j)))

namespace Table

variable {n : ℕ}

abbrev Edge (n : ℕ) := Fin n × Fin n → Curve

def edge (e o : Bool) (A : Table n) : Edge n := fun i => A (e,o,i.1,i.2)

lemma edge_continuous (e o : Bool) : Continuous (edge (n := n) e o) :=
  continuous_pi fun i => continuous_apply (e,o,i.1,i.2)

def sample (B : Edge n) (i : Channel n) := project (B i.2 (probe i.1))

lemma sample_continuous : Continuous (sample (n := n)) :=
  continuous_pi fun i => project_continuous.comp
    ((continuous_eval_const (probe i.1)).comp (continuous_apply i.2))

def side (e : Bool) (A : Table n) := A.grid e

lemma side_continuous (e : Bool) : Continuous (side (n := n) e) :=
  sample_continuous.comp (edge_continuous e false)

def Starts (μ : Measure (Table n)) : Prop :=
  IndepFun (edge false false) (edge true false) μ

private lemma pair_law {μ : Measure (Table n)} [IsProbabilityMeasure μ] (h : Starts μ) :
    μ.map grid = ((μ.map (side false)).prod (μ.map (side true))).map
      (fun p e => if e then p.2 else p.1) := by
  have hi : IndepFun (side false) (side true) μ :=
    h.comp sample_continuous.measurable sample_continuous.measurable
  have hf := (side_continuous (n := n) false).measurable
  have hg := (side_continuous (n := n) true).measurable
  have hm : Measurable (fun p : (Channel n → UnitDisk) × (Channel n → UnitDisk) =>
      fun e : Bool => if e then p.2 else p.1) := by
    apply Measurable.of_eval
    intro e
    cases e
    · exact measurable_fst
    · exact measurable_snd
  rw [← hi.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,
    Measure.map_map hm (hf.prodMk hg)]
  congr 1
  funext A e
  cases e <;> rfl

theorem determined {μ ν : Measure (Table n)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x.Factorization) (hν : ∀ᵐ x ∂ν, x.Factorization)
    (h : Starts μ) (h' : Starts ν) (hm : ∀ e : Bool, ∀ m : ℕ,
      ∀ (s : Fin m → Bool) (i : Fin m → Channel n),
        (∫ A, monomial s i (A.grid e) ∂μ) = ∫ A, monomial s i (A.grid e) ∂ν) :
    μ = ν := by
  have hs (e : Bool) : μ.map (side e) = ν.map (side e) := by
    have hg := (side_continuous (n := n) e).measurable
    apply law_of_moments
    intro m s i
    rw [integral_map hg.aemeasurable (continuous_monomial s i).aestronglyMeasurable,
      integral_map hg.aemeasurable (continuous_monomial s i).aestronglyMeasurable]
    exact hm e m s i
  exact grid_law hμ hν (by rw [pair_law h,pair_law h',hs,hs])

end Table

end Kpz.Profile.UniformColour.Certificate.Square.Disk
