import Kpz.Profile.ScatterGaugeMerge
import Kpz.Profile.LimitPhysicalInputs

/-!
# A common list space at several cutoffs

The data that determine the classical average are fixed as the lattice
scale varies. A realization also specifies the active lattice marks and
the exceptional set for comparing both lists.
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
variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {κ : Kernel ℝ Ω}
  {J : JointRows hS q Q κ} {F G : ℝ × Ω → X → ℂ}

structure SignedLaw (X : Type*) [MeasurableSpace X] where
  ρ : FiniteMeasure X
  a : X → ℕ
  l : X → RowLabel
  B : Set X
  P : Set X

namespace SignedLaw

def both (u v : SignedLaw X) : SignedLaw (Bool × X) where
  ρ := merge u.ρ v.ρ
  a := pair u.a v.a
  l := pair u.l v.l
  B := tags u.B v.B
  P := tags u.P v.P

variable [Nonempty X]

def cost (u : SignedLaw X) (Q : Matrix (Fin d) (Fin d) ℂ) :=
  ∫ s, classicalSample u.B u.P u.a u.l Q s ∂sampleLaw u.ρ.mass u.ρ.normalize

def mean (u : SignedLaw X) (F : ℝ × Ω → X → ℂ) :=
  meanProduct u.ρ.mass u.ρ.normalize F

structure Realization (u : SignedLaw X) (J : JointRows hS q Q κ)
    (F : ℝ × Ω → X → ℂ) (N R D : ℝ) : Prop where
  heights : Measurable u.a
  widths : Measurable (fun x => (u.l x).r)
  small : ∀ x, (u.l x).r ≤ 1
  active : MeasurableSet u.B
  measurable : Measurable (Function.uncurry F)
  unit : ∀ p x, ‖F p x‖ = 1
  matching : ∃ A W : Set X,
    Marks hS J.spectrum u.a u.l N A u.P F ∧
    MarkBounds u.ρ.mass u.ρ.normalize (fun x => (u.l x).v) W N R D ∧
    (∀ x ∉ W, 1 ≤ R * (u.l x).r) ∧
    (∀ x ∉ W, x ∈ A ↔ x ∈ u.B)

variable {u v : SignedLaw X}

lemma merge_rows {A B : Set X}
    (ha : Marks hS J.spectrum u.a u.l N A u.P F)
    (hb : Marks hS J.spectrum v.a v.l N B v.P G) :
    Marks hS J.spectrum (u.both v).a (u.both v).l N (tags A B) (u.both v).P
      (fun p => pair (F p) (G p)) := by
  have hu : ∀ x, (u.both v).a x ≤ d := by
    rintro ⟨b,x⟩
    cases b
    · exact hb.upper x
    · exact ha.upper x
  have hl : ∀ x, 1 ≤ (u.both v).a x := by
    rintro ⟨b,x⟩
    cases b
    · exact hb.lower x
    · exact ha.lower x
  refine ⟨hu,hl,measurable_tags ha.sign hb.sign,?_,?_,?_⟩
  · rintro ⟨b,x⟩ hx
    cases b
    · exact hb.width_le x hx
    · exact ha.width_le x hx
  · rintro ⟨b,x⟩ hx
    cases b
    · exact hb.active x hx
    · exact ha.active x hx
  · rintro ⟨b,x⟩ hx
    cases b
    · exact hb.inactive x hx
    · exact ha.inactive x hx

lemma joint_pair (hf : Measurable (Function.uncurry F)) (hg : Measurable (Function.uncurry G)) :
    Measurable (Function.uncurry (fun p => pair (F p) (G p))) :=
  Measurable.ite (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const)
    (hf.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
    (hg.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

variable (ha : u.Realization J F N R D) (hb : v.Realization J G N R E)
include ha hb

theorem Realization.both : (u.both v).Realization J (fun p => pair (F p) (G p)) N R (D+E) := by
  refine ⟨measurable_pair ha.heights hb.heights,?_,?_,measurable_tags ha.active hb.active,
    joint_pair ha.measurable hb.measurable,fun p => pair_unit (ha.unit p) (hb.unit p),?_⟩
  · change Measurable (fun x => (pair u.l v.l x).r)
    rw [pair_comp _ _ RowLabel.r]
    exact measurable_pair ha.widths hb.widths
  · rintro ⟨b,x⟩
    cases b
    · exact hb.small x
    · exact ha.small x
  obtain ⟨A,W,ha₁,ha₂,ha₃,ha₄⟩ := ha.matching
  obtain ⟨B,V,hb₁,hb₂,hb₃,hb₄⟩ := hb.matching
  refine ⟨tags A B,tags W V,merge_rows ha₁ hb₁,?_,?_,?_⟩
  · change MarkBounds _ _ (fun x => (pair u.l v.l x).v) _ _ _ _
    rw [pair_comp _ _ RowLabel.v]
    exact merge_bounds ha₂ hb₂
  · rintro ⟨b,x⟩ hx
    cases b
    · exact hb₃ x hx
    · exact ha₃ x hx
  · rintro ⟨b,x⟩ hx
    cases b
    · exact hb₄ x hx
    · exact ha₄ x hx

theorem Realization.mean_both :
    (u.both v).mean (fun p => pair (F p) (G p)) = (fun p => u.mean F p * v.mean G p) :=
  funext (merge_product u.ρ v.ρ ha.measurable hb.measurable ha.unit hb.unit)

end SignedLaw
end Kpz.Profile.Gauge
