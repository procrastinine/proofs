import Kpz.Profile.ScatterGaugeViewBound
import Kpz.Profile.ScatterGaugeDiagram

/-!
# Tests coded by boundaries of blocks

A test on two observation slices can be specified by a finite set
of cuts and coefficients whose sum is zero. In this representation
nearby spins with the same test coefficient need only two endpoints.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Matrix MeasureTheory ProbabilityTheory Kpz.LaxFamily
open scoped ComplexConjugate ProbabilityTheory Matrix.Norms.L2Operator
namespace Kpz.Profile.Gauge
open Scatter Cut

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Fin n → Kernel ℝ Ω} [∀ i, IsMarkovKernel (κ i)]
  {ι α β γ : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β] [Fintype γ]
  {l : ι → RowLabel} {L M : List ι} {N R K U : ℝ}
  {V T : (ι → Plane (Fin d)) → ι → Plane (Fin d)}

structure Cuts (γ : Type) (L M : List ι) where
  final : γ → Bool
  left : γ → List ι
  right : γ → List ι
  split : ∀ j, left j ++ right j = if final j then M else L

namespace Cuts

variable (C : Cuts γ L M)

def entry (hV : Reorders l L M V) (j : γ) : View d l L where
  left := C.left j
  right := C.right j
  act := if C.final j then V else id
  order := by
    rw [C.split j]
    split
    · exact hV
    exact Reorders.identity _ _

def evaluate (u : γ → ℝ) (X Y : ι → Matrix (Fin d) (Fin d) ℂ) :=
  mix u fun j => ((C.right j).map (if C.final j then Y else X)).sum

lemma observed_eq (hV : Reorders l L M V) (b : ι → ℕ) (u : γ → ℝ)
    (p : ι → Plane (Fin d)) :
    View.observed (C.entry hV) b u p = C.evaluate u
      (fun i => spin (planeLaws d b i) (l i) (p i))
      (fun i => spin (planeLaws d b i) (l i) (V p i)) := by
  unfold View.observed evaluate
  congr 1
  funext j
  unfold View.cutSpin entry
  dsimp only
  cases C.final j <;> simp

def factorTable (a : ι → Fin (d-1)) (l : ι → RowLabel) (N : ℝ)
    {q Q : Matrix (Fin d) (Fin d) ℂ} {μ : Kernel ℝ Ω}
    (J : JointRows hS q Q μ) (i j : γ) :=
  cutVariance N μ (J.listFactor a l N (C.right i)) (J.listFactor a l N (C.right j))

def expense (_C : Cuts γ L M) (u v : γ → ℝ) (Q : Matrix (Fin d) (Fin d) ℂ) (U N : ℝ) :=
  (∑ i, |u i|)*(∑ j, |v j|)*View.tolerance Q (Fintype.card ι) U N/2

variable {s : ℝ} (A : Observation α l R K L) (B : Observation β l R K M)

structure Test (C : Cuts γ L M) (A : Observation α l R K L)
    (t : α → ℝ) (u : γ → ℝ) (d : ℕ) [NeZero d] : Prop where
  centered : ∑ i, u i = 0
  value : ∀ X Y : ι → Matrix (Fin d) (Fin d) ℂ, C.evaluate u X Y = testValue A t X

structure FinalTest (C : Cuts γ L M) (B : Observation β l R K M)
    (t : β → ℝ) (u : γ → ℝ) (d : ℕ) [NeZero d] : Prop where
  centered : ∑ i, u i = 0
  value : ∀ X Y : ι → Matrix (Fin d) (Fin d) ℂ, C.evaluate u X Y = testValue B t Y

structure Rotation (C : Cuts γ L M) (A : Observation α l R K L)
    (B : Observation β l R K M) (u : γ → ℝ) (d : ℕ) [NeZero d] : Prop where
  centered : ∑ i, u i = 0
  value : ∀ X Y : ι → Matrix (Fin d) (Fin d) ℂ,
    C.evaluate u X Y = R • (mix B.w Y - mix A.w X)

theorem correlation_observed (hT : Reorders l L M T)
    (hV : Reorders (fun i => moved (l i) s) L M V) (hc : Continuous V)
    (hs : Separated (fun i => moved (l i) s) L) (b : ι → ℕ)
    {f : α → ℝ} {g : β → ℝ} {u v : γ → ℝ}
    (hu : C.Test A f u d) (hv : C.FinalTest B g v d)
    (τ : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℝ) :
    correlation A B (planeLaws d b) T τ f g s =
      ∫ p, τ (View.observed (C.entry hV) b u p * View.observed (C.entry hV) b v p)
        ∂Measure.pi (planeLaws d b) := by
  rw [correlation_eq A B (planeLaws_invariant d b) hT hs hV hc]
  simp_rw [observed_eq,hu.value,hv.value]
  rfl

theorem rotation_observed (hT : Reorders l L M T)
    (hV : Reorders (fun i => moved (l i) s) L M V) (hc : Continuous V)
    (hs : Separated (fun i => moved (l i) s) L) (b : ι → ℕ)
    {u : γ → ℝ} (hu : C.Rotation A B u d) :
    rotationError A B (planeLaws d b) T s =
      ∫ p, ‖View.observed (C.entry hV) b u p‖^2 ∂Measure.pi (planeLaws d b) := by
  rw [rotationError_eq A B (planeLaws_invariant d b) hT hs hV hc]
  simp_rw [observed_eq,hu.value]
  rfl

end Cuts
end Kpz.Profile.Gauge
