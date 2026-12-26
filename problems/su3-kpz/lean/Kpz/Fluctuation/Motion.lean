import Kpz.Fluctuation.Probability

/-!
# Point transformations of the field

Conjugation acts on the spectrum by precomposition. Its inverse
gives the reverse transformation. The state at the constant vector
is unchanged, hence the transformations preserve the probability law.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.Transport Kpz.Fibre Kpz.Profile.Cut Kpz.ZeroMomentum

variable {q : Mat (Fin d)} {b : ℕ → ℤ} {t : ℝ} {X Y : ℕ → Hs d}

open UniformSpace

open Kpz.ModeExclusion.Quantum

variable {Z : ℕ → Hs d} {F : Window d L}

variable {A B : Operator d}

open MeasureTheory WeakDual
open scoped IsMulCommutative ENNReal CompactlySupported

variable {V : Space d ≃ₗᵢ[ℂ] Space d}

lemma points_ext {x y : Points d} (he : ∀ A, symbol d A x = symbol d A y) : x = y :=
  WeakDual.CharacterSpace.ext fun A => he A

namespace Substitutes

def move (h : Substitutes V) : C(Points d,Points d) :=
  WeakDual.CharacterSpace.compContinuousMap h.action

lemma symbol_move (h : Substitutes V) (A : observables d) (x : Points d) :
    symbol d A (h.move x) = symbol d (h.action A) x := rfl

lemma move_inverse (h : Substitutes V) (x : Points d) : h.reverse.move (h.move x) = x := by
  apply points_ext
  intro A
  rw [symbol_move,symbol_move,action_reverse]

def transform (h : Substitutes V) : Points d ≃ₜ Points d where
  toFun := h.move
  invFun := h.reverse.move
  left_inv := h.move_inverse
  right_inv := h.reverse.move_inverse
  continuous_toFun := h.move.continuous
  continuous_invFun := h.reverse.move.continuous

lemma invariant (h : Substitutes V) (f : C(Points d,ℂ)) :
    ∫ ω, f (h.transform ω) ∂fieldLaw d = ∫ ω, f ω ∂fieldLaw d := by
  obtain ⟨A,rfl⟩ := (symbol d).surjective f
  change ∫ ω, symbol d (h.action A) ω ∂fieldLaw d = ∫ ω, symbol d A ω ∂fieldLaw d
  rw [integral_symbol,integral_symbol,action_apply,h.reverse.fixed]
  exact (congrArg (fun z => ⟪z,V (A.val (unitVec d))⟫_ℂ) h.fixed.symm).trans
    (V.inner_map_map _ _)

theorem preserving (h : Substitutes V) :
    MeasurePreserving h.transform (fieldLaw d) (fieldLaw d) := by
  have hm := h.transform.continuous.measurable
  refine ⟨hm,?_⟩
  have : (Measure.map h.transform (fieldLaw d)).Regular := Measure.Regular.map h.transform
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  refine (integral_map hm.aemeasurable (f:=⇑f) f.continuous.aestronglyMeasurable).trans ?_
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,← integral_complex_ofReal]
  exact h.invariant (realLift f)

end Substitutes

def fieldTime (hd : 2 ≤ d) (t : ℝ) := (flow_substitutes hd t).transform

lemma fieldTime_zero (hd : 2 ≤ d) (ω : Points d) : fieldTime hd 0 ω = ω := by
  have he (A : observables d) : (flow_substitutes hd 0).action A = A := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    rw [Substitutes.action_apply,flow_symm,neg_zero,flow_apply,flow_apply,evolution_zero,evolution_zero]
  apply points_ext
  intro A
  exact congrArg (fun B => symbol d B ω) (he A)

theorem fieldTime_add (hd : 2 ≤ d) (s t : ℝ) (ω : Points d) :
    fieldTime hd (s+t) ω = fieldTime hd t (fieldTime hd s ω) := by
  have he (A : observables d) : (flow_substitutes hd (s+t)).action A =
      (flow_substitutes hd s).action ((flow_substitutes hd t).action A) := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    simp only [Substitutes.action_apply,flow_symm,flow_apply,neg_add_rev,evolution_add]
  apply points_ext
  intro A
  exact congrArg (fun B => symbol d B ω) (he A)

end Kpz.Fluctuation
