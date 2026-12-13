import Kpz.Profile.WaveModel
import Kpz.Profile.WaveCutoff
import Kpz.Profile.LimitMarked
import Kpz.Profile.ScatterCoupling

/-!
# Thinning a signed collection of rows

Unused marks act by the identity. This convention lets a single list
of potential marks realize the quantum and classical samples, even
when their total intensities differ.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


open scoped NNReal

variable {X : Type*} [MeasurableSpace X] {A : Set X} {r : ℝ≥0} {ν : Measure X}
  {i : X → RowIndex d × Bool} {v : X → ℝ}

namespace JointRows

variable (J : JointRows hS q Q κ)

open Classical in
def field (A : Set X) (i : X → RowIndex d × Bool) (v : X → ℝ)
    (p : ℝ × Ω) (x : X) : ℂ := if x ∈ A then J.signed p (i x) (v x) else 1

theorem field_measurable (ha : MeasurableSet A) (hi : Measurable i) (hv : Measurable v) :
    Measurable (Function.uncurry (J.field A i v)) := by
  classical
  exact Measurable.ite (measurable_snd ha)
    (J.signed_measurable.comp (measurable_fst.prodMk ((hi.prodMk hv).comp measurable_snd)))
    measurable_const

omit [MeasurableSpace X] in
theorem field_unit (A : Set X) (i : X → RowIndex d × Bool) (v : X → ℝ)
    (p : ℝ × Ω) (x : X) : ‖J.field A i v p x‖ = 1 := by
  unfold field
  split
  · exact J.signed_unit _ _ _
  exact norm_one

lemma field_integrable [IsProbabilityMeasure ν] (ha : MeasurableSet A)
    (hi : Measurable i) (hv : Measurable v) (p : ℝ × Ω) :
    Integrable (J.field A i v p) ν :=
  (integrable_const (1:ℝ)).mono'
    ((J.field_measurable ha hi hv).comp measurable_prodMk_left).aestronglyMeasurable
    (.of_forall fun _ => (J.field_unit _ _ _ _ _).le)

lemma field_phase [IsProbabilityMeasure ν] (ha : MeasurableSet A)
    (hi : Measurable i) (hv : Measurable v) (p : ℝ × Ω) :
    poissonPhase r ν (J.field A i v p) =
      (r:ℝ) * ∫ x, A.indicator (fun y => (J.signed p (i y) (v y)).im) x ∂ν := by
  have he : (∫ x, (J.field A i v p x).im ∂ν) = (∫ x, J.field A i v p x ∂ν).im :=
    integral_im (J.field_integrable (ν := ν) ha hi hv p)
  rw [poissonPhase,← he]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ A <;> simp [field,hx]

lemma field_loss [IsProbabilityMeasure ν] (ha : MeasurableSet A)
    (hi : Measurable i) (hv : Measurable v) (p : ℝ × Ω) :
    poissonLoss r ν (J.field A i v p) =
      (r:ℝ) * ∫ x, A.indicator (fun y => 1 - (J.signed p (i y) (v y)).re) x ∂ν := by
  have h := J.field_integrable (ν := ν) ha hi hv p
  have h' : Integrable (fun x => (J.field A i v p x).re) ν := h.re
  have he : (∫ x, (J.field A i v p x).re ∂ν) = (∫ x, J.field A i v p x ∂ν).re :=
    integral_re h
  rw [poissonLoss,← he]
  congr 1
  have hs : (1:ℝ) = ∫ _ : X, (1:ℝ) ∂ν := by simp
  rw [hs,← integral_sub (integrable_const 1) h']
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ A <;> simp [field,hx]

lemma physical_index {a s : ℕ} (ha : a ≤ d) (ha₁ : 1 ≤ a) {j : RowIndex d}
    (hj : j.1.val+1 = a) (hs : j.2+1 = s) (u : ℝ) :
    Diagonal J.spectrum ((exteriorRectangle ha s).realGate S hS ha ha₁ u).Trow
      (fun p => J.F p j u) := by
  subst a s
  exact J.diagonal j u

theorem field_marks {x t N ε R C : ℝ} {m : ℕ} {Ψ : ℝ → ℝ → ℝ → ℝ}
    (w : CoupledDistribution X Q Ψ m C N ε R x t) :
    Marks hS J.spectrum w.a w.l N w.A w.P
      (J.field w.A w.idx (fun y => N * (w.l y).v)) := by
  refine ⟨w.upper,w.lower,w.sign,w.width_le,?_,?_⟩
  · intro y hy
    let u := N * (w.l y).v
    apply (J.physical_index (w.upper y) (w.lower y)
      (w.idx_height y hy) (w.idx_width y hy) u).congr
    filter_upwards with p
    by_cases hs : y ∈ w.P <;> simp [markMultiplier,field,signed,hy,w.idx_sign y hy,hs,u]
  · intro y hy
    filter_upwards with p
    simp [field,hy]

omit [MeasurableSpace X] in
theorem field_diagonal (i : X → RowIndex d × Bool) (v : X → ℝ) (x : X) :
    Diagonal J.spectrum (orientedRow (rectangularRows S hS) (i x) (v x))
      (fun p => J.field Set.univ i v p x) := by
  apply (J.signed_diagonal (i x) (v x)).congr
  exact .of_forall fun _ => by simp [field]

end JointRows

end Kpz.Profile.Cut
