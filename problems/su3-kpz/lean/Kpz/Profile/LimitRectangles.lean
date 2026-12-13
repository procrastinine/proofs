import Kpz.Profile.LimitProducts
import Kpz.Profile.LimitTrace
import Kpz.Profile.ScatterRectangular

/-!
# From the rectangular trace formula to comparison of phase averages

At a separated sample the two signed lists share a normalized scalar
product at the cut. Three cut identities and the reordering of the
classical planes reduce the comparison to the rectangular trace estimate.
The powers of the list length and the inverse separation are fixed by
that estimate.
-/
noncomputable section
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ProbabilityTheory
namespace Kpz.Profile

open Kpz.Rows.Gate Scatter
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {κ : Kernel ℝ Ω} {F : ℝ × Ω → X → ℂ}
variable {d : ℕ} [NeZero d] {q Q : Matrix (Fin d) (Fin d) ℂ} {Ψ : ℝ → ℝ → ℝ → ℝ}
variable {N C R J : ℝ} {s : Sample X}

/-- The two self-pairings and the mixed pairing, in the normalization
where the quantum charges have already been divided by N. -/
def CutIdentities {ι : Type} [Fintype ι] (N : ℝ) (κ : Kernel ℝ Ω)
    (F : ℝ × Ω → X → ℂ) (s : Sample X) (U A H : Matrix ι ι ℂ) : Prop :=
  ∃ S : Set X, MeasurableSet S ∧
    cutOverlap N κ (leftProduct S F s) (leftProduct S F s) = (tauA (A*A)).re ∧
    cutOverlap N κ (rightProduct S F s) (rightProduct S F s) = (tauA (H*H)).re ∧
    cutOverlap N κ (leftProduct S F s) (rightProduct S F s) = (tauA (Uᴴ*A*U*H)).re

/-- Exact finite-dimensional data for one pair of lists. The register
space and the label set may vary with the sample, so there is no choice
of a common dimension or a measurable family of matrix bases. -/
def RectangleMatch (Q : Matrix (Fin d) (Fin d) ℂ) (N R : ℝ) (κ : Kernel ℝ Ω)
    (F : ℝ × Ω → X → ℂ) (s : Sample X) (J : ℝ) : Prop :=
  ∃ (α ι : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Fintype ι)
    (_ : DecidableEq ι) (_ : Nonempty ι)
    (ν : α → Measure (Plane (Fin d))) (_ : ∀ i, IsProbabilityMeasure (ν i))
    (l : α → RowLabel) (B : Coherent ι (α → Plane (Fin d)) (Measure.pi ν))
    (Z : ∀ i, Rectangle ι (Fin d) N (l i)) (U : α → α → unitaryGroup ι ℂ)
    (L M : List α) (T : (α → Plane (Fin d)) → α → Plane (Fin d)),
    Fintype.card α ≤ s.1 ∧ Invariant ν ∧ Geometry l R N ∧ Moments B Z ∧
    (L ++ M).Nodup ∧ Reorders l (L ++ M) (M ++ L) T ∧
    (∀ i ∈ L, ∀ j ∈ M, QuantumExchange Z i j (U i j).val) ∧
    CutIdentities N κ F s (blockUnitary U L M) (quantumCharge Z Q L) (quantumCharge Z Q M) ∧
    J = classicalCost ν l Q L M T

/-- The separated-list error follows from the cut, coherence and
interchange identities. -/
theorem RectangleMatch.error (h : RectangleMatch Q N R κ F s J)
    (hq : Q.IsHermitian) (ht : trace Q = 0) (hrow : RowBound N C κ F) (hc : 0 ≤ C)
    (hC : costConstant Q ≤ C) :
    |quantumCost N κ F s - J| ≤ C*(1+(s.1:ℝ))^14*R^15*N^(-(1/6:ℝ)) := by
  obtain ⟨α,ι,_,_,_,_,_,ν,_,l,B,Z,U,L,M,T,hlen,hν,hg,hm,hl,hp,hU,
    ⟨S,hs,hA,hH,hAH⟩,hJ⟩ := h
  rw [hrow.trace_cost hc hs s _ _ _ hA hH hAH,hJ]
  have hN := zero_lt_one.trans_le hg.scale_one
  have hR := zero_lt_one.trans_le hg.one
  apply (rectangular_cost U hν hg hm hl hp hq ht hU).trans
  rw [neg_div]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul hC (by gcongr) (by positivity) hc

/-- The finite-scale model inputs with exact identities on separated
lists. Q is the charge in the unit susceptibility normalization used
in the two traces. -/
def RectangularComparison (X Ω : Type*) [MeasurableSpace X] [MeasurableSpace Ω]
    {d : ℕ} [NeZero d] (q : Matrix (Fin d) (Fin d) ℂ) (Ψ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ (a : ℕ) (C : ℝ) (Q : Matrix (Fin d) (Fin d) ℂ),
    1 ≤ C ∧ Q.IsHermitian ∧ trace Q = 0 ∧ costConstant Q ≤ C ∧
    ∀ᶠ N : ℝ in atTop, ∀ ε R : ℝ, 0 < ε → ε < 1/4 → 4/ε ≤ R → R ≤ N/2 →
      ∀ x t : ℝ, ∃ w : MatchedProducts X Ω q Ψ a C N ε R x t,
        ∀ᵐ s ∂sampleLaw w.r w.ν, s ∉ excludedMarks w.v w.unmatched R →
          RectangleMatch Q N R w.κ w.F s (w.J s)

theorem RectangularComparison.productComparison (h : RectangularComparison X Ω q Ψ) :
    ProductComparison X Ω q Ψ := by
  obtain ⟨a,C,Q,hC,hq,ht,hc,hr⟩ := h
  refine ⟨a,15,14,1/6,C,by norm_num,hC,?_⟩
  filter_upwards [hr] with N hN ε R hε hu hl hR x t
  obtain ⟨w,hw⟩ := hN ε R hε hu hl hR x t
  refine ⟨⟨w,?_⟩⟩
  filter_upwards [hw] with s hs he
  exact (hs he).error hq ht w.row (zero_le_one.trans hC) hc

end Kpz.Profile
