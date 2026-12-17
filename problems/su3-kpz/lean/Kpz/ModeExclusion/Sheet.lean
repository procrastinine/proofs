import Kpz.ModeExclusion.Coupled
import Kpz.ModeExclusion.Peak

/-!
# Two endpoints of a variational height transition

Write the independent inputs as outside data U and noise V on the
initial block. The outside data also contain the sheet, which is
reused at both endpoints. The positions, scales and the two copies
of the initial noise are kept explicit.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}
variable {r : ℝ≥0}

namespace Growth

variable {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    {P : Measure U} {Q : Measure V} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {v : ℝ≥0} {x l a C R : ℝ}


/-- Variational data at a fixed time. The physical spatial scale is l,
the height scale is a, and x is measured relative to the drift.
The sections of the sheet are expressed in scaled coordinates. -/
structure Sheet (P : Measure U) (Q : Measure V) (r v : ℝ≥0) (x l a C : ℝ) where
  initial : U × V → ℝ → ℝ
  sectionAt : Bool → U → ℝ → ℝ
  height : Bool → U × V → ℝ
  block : V → ℝ
  increment : ∀ u i, initial (u,i) r - initial (u,i) 0 = block i
  outside : ∀ u i j, ∃ b c,
    (∀ y ≤ 0, initial (u,j) y = initial (u,i) y + b) ∧
    (∀ y ≥ (r:ℝ), initial (u,j) y = initial (u,i) y + c)
  formula : ∀ᵐ ω ∂P.prod Q, ∀ e,
    IsLUB (Set.range (score (initial ω) (sectionAt e ω.1) (endpoint x r e) l a))
      (height e ω)
  input : HasLaw block (gaussianReal 0 r) Q
  output : HasLaw (fun ω => height true ω - height false ω) (gaussianReal 0 r) (P.prod Q)
  brownian : ∀ e, BrownianControl (P.prod Q)
    (fun ω s => (initial ω (endpoint x r e + l*s) - initial ω (endpoint x r e))/a) v C
  airy : ∀ e, UnitControl (P.prod Q) (fun ω => sectionAt e ω.1) C

def sheetCost (v C : ℝ) := excursion (2^9 * (2*splitCost v C + 2^9*(2*C+C)))

namespace Sheet

variable (D : Sheet P Q r v x l a C)

def difference (ω : U × V) := D.height true ω - D.height false ω - D.block ω.2

def safe (R : ℝ) (ω : U × V) :=
  (∀ e, IsLUB (Set.range (score (D.initial ω) (D.sectionAt e ω.1) (endpoint x r e) l a))
    (D.height e ω)) ∧
  (∀ e, remoteLow (score (D.initial ω) (D.sectionAt e ω.1) (endpoint x r e) l a) R)

lemma safe_event (ha : 0 < a) (hc : 0 ≤ C) (hr : 1 ≤ R) :
    ∃ E : Set (U × V), MeasurableSet E ∧ R^12 * (P.prod Q).real E ≤ 2*sheetCost v C ∧
      ∀ᵐ ω ∂P.prod Q, ω ∉ E → D.safe R ω := by
  obtain ⟨A,ma,ha',ga⟩ := localize ha hc hr (D.brownian false) (D.airy false)
  obtain ⟨B,mb,hb',gb⟩ := localize ha hc hr (D.brownian true) (D.airy true)
  refine ⟨A ∪ B,ma.union mb,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left (measureReal_union_le _ _) (by positivity :
      0 ≤ R^12)).trans ?_
    unfold sheetCost
    linarith
  · filter_upwards [D.formula,ga,gb] with ω hw h₁ h₂ hω
    exact ⟨hw,fun e => by
      cases e
      · exact h₁ (fun h => hω (Or.inl h))
      · exact h₂ (fun h => hω (Or.inr h))⟩

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
lemma safe_agree (hl : 0 ≤ l) (hr : 0 < R) (hx : 2*(r:ℝ) ≤ |x|) (hd : 2*l*R ≤ |x|)
    (u : U) (i j : V) (hi : D.safe R (u,i)) (hj : D.safe R (u,j)) :
    D.height true (u,i) - D.height false (u,i) =
    D.height true (u,j) - D.height false (u,j) :=
  agreement (S:=fun e => D.sectionAt e u) (u:=fun e => D.height e (u,j))
    (v:=fun e => D.height e (u,i)) r.coe_nonneg hr hl hx hd
      (D.outside u j i) hj.1 hi.1 hj.2 hi.2

end Sheet

end Growth
end Kpz.ModeExclusion
