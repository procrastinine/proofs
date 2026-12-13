import Kpz.Profile.WaveSquareCouple
import Kpz.Profile.WaveSquareJoinedProjection
import Kpz.Profile.WaveSquareAxisLaw

/-!
# Adding length in one direction

Two completions of the same incoming edge give the pre-increment square
and its independent copy relative to the new edge. This couples the
conjugation identity to a first variation formula in which all random
matrices multiplying the linear noise can be separated from it.
-/

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square Square.Disk Square.Disk.Table

variable {n : ℕ} [NeZero n] {t u : ℝ} {T : Bool → ℝ}
  {ν : ProbabilityMeasure (Table n)}

lemma SquareLaw.ordered (h : SquareLaw T ν) (ht : ∀ e, 0 ≤ T e) (e : Bool) :
    Paired e (ν : Measure (Table n)) (axisLaw n (T e)) (axisLaw n (T (!e))) := by
  have hp : MeasurePreserving Table.pair (ν : Measure (Table n))
      ((axisLaw n (T false)).prod (axisLaw n (T true))) :=
    ⟨pair_measurable,h.pair_distribution ht⟩
  cases e
  · exact hp
  exact Measure.measurePreserving_swap.comp hp

lemma axis_product (n : ℕ) [NeZero n] (ht : 0 ≤ t) (hu : 0 ≤ u) :
    MeasurePreserving productEdge ((axisLaw n t).prod (axisLaw n u))
      (axisLaw n (t+u)) := by
  have hm := productEdge_continuous (n:=n) |>.measurable
  let : IsProbabilityMeasure (((axisLaw n t).prod (axisLaw n u)).map productEdge) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  exact ⟨hm,((axis_rowLaw n ht).concat (axis_rowLaw n hu)).unique (axis_rowLaw n (add_nonneg ht hu))⟩

lemma axis_append (n : ℕ) [NeZero n] (e : Bool) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    MeasurePreserving (fun p => appendEdge e p.1 p.2) ((axisLaw n t).prod (axisLaw n u))
      (axisLaw n (t+u)) := by
  cases e
  · exact axis_product n ht hu
  rw [add_comm]
  exact (axis_product n hu ht).comp Measure.measurePreserving_swap

namespace Physical

abbrev timed (n : ℕ) [NeZero n] (T : Bool → ℝ) : Measure (Table n) := distribution n T

def update (T : Bool → ℝ) (e : Bool) (u : ℝ) (b : Bool) := if b=e then u else T b

@[simp] lemma update_here (T : Bool → ℝ) (e : Bool) (u : ℝ) : update T e u e = u :=
  by simp [update]

@[simp] lemma update_other (T : Bool → ℝ) (e : Bool) (u : ℝ) : update T e u (!e) = T (!e) := by
  cases e <;> rfl

lemma update_nonneg (ht : ∀ e, 0 ≤ T e) (e : Bool) (hu : 0 ≤ u) :
    ∀ b, 0 ≤ update T e u b := by
  intro b
  unfold update
  split
  · exact hu
  exact ht b

def intervalLaw (n : ℕ) [NeZero n] (T : Bool → ℝ) (e : Bool) (u : ℝ) :=
  (axisLaw n (T e)).prod (timed n (update T e u))

instance intervalLaw_probability (e : Bool) : IsProbabilityMeasure (intervalLaw n T e u) := by
  unfold intervalLaw
  infer_instance

lemma update_paired (n : ℕ) [NeZero n] (ht : ∀ e, 0 ≤ T e) (e : Bool) (hu : 0 ≤ u) :
    Paired e (timed n (update T e u)) (axisLaw n u) (axisLaw n (T (!e))) := by
  have h := update_nonneg ht e hu
  simpa only [update_here,update_other] using (actual n h).ordered h e

lemma update_transverse (n : ℕ) [NeZero n] (ht : ∀ e, 0 ≤ T e) (e o : Bool) (hu : 0 ≤ u) :
    MeasurePreserving (Table.edge (!e) o) (timed n (update T e u)) (axisLaw n (T (!e))) := by
  have h := update_nonneg ht e hu
  simpa only [update_other] using (actual n h).marginal h (!e) o

lemma interval_old (n : ℕ) [NeZero n] (ht : ∀ e, 0 ≤ T e) (e o : Bool) (hu : 0 ≤ u) :
    MeasurePreserving (partialSquare e o) (intervalLaw n T e u) (timed n T) ∧
      (∀ᵐ p ∂intervalLaw n T e u, (partialSquare e o p).Factorization ∧
        ordered e (partialSquare e o p) = (p.1,Table.edge (!e) o p.2)) :=
  ((actual n ht).ordered ht e).strip (actual n ht).factored (update_transverse n ht e o hu)

lemma interval_independent (n : ℕ) [NeZero n] (ht : ∀ e, 0 ≤ T e) (e : Bool) (hu : 0 ≤ u) :
    MeasurePreserving (fun p => (partialSquare e false p,Table.edge e false p.2))
      (intervalLaw n T e u) ((timed n T).prod (axisLaw n u)) :=
  ((actual n ht).ordered ht e).independent (actual n ht).factored (update_paired n ht e hu)

theorem interval_new (n : ℕ) [NeZero n] (ht : ∀ e, 0 ≤ T e) (e : Bool) (hu : 0 ≤ u) :
    MeasurePreserving (enlarged e) (intervalLaw n T e u) (timed n (update T e (T e + u))) :=
  ((actual n ht).ordered ht e).glue (actual n ht).factored (update_paired n ht e hu)
    (actual n (update_nonneg ht e hu)).factored (update_transverse n ht e true hu)
    (update_paired n ht e (add_nonneg (ht e) hu))
    (actual n (update_nonneg ht e (add_nonneg (ht e) hu))).factored
    (axis_append n e (ht e) hu)

theorem interval_identity (n : ℕ) [NeZero n] (ht : ∀ e, 0 ≤ T e) (e : Bool) (hu : 0 ≤ u)
    (K₀ : Schur.Op Circle.Space)
    (hk : ∀ i : ℤ, K₀ (Circle.basis i) = if 0 ≤ i then Circle.basis i else -(Circle.basis i)) :
    ∀ᵐ p ∂intervalLaw n T e u,
      let X := Circle.directed p.2 e false
      let F := Circle.rotor K₀ (enlarged e p)
      let G := Circle.rotor K₀ (partialSquare e false p)
      Circle.rotor K₀ (partialSquare e true p) = ↑X * F * ↑X⁻¹ ∧
      F-G = if e then -((1-F)*(1-↑X⁻¹)*G) else F*(1-↑X⁻¹)*(1-G) := by
  have hB : ∀ᵐ p ∂intervalLaw n T e u, p.2.Factorization :=
    measurePreserving_snd.quasiMeasurePreserving.ae (actual n (update_nonneg ht e hu)).factored
  filter_upwards [(interval_old n ht e true hu).2,hB,(interval_old n ht e false hu).2]
    with p hA hB hD
  have hC : (enlarged e p).Factorization := concat_factor hA.1 hB (congrArg Prod.snd hA.2)
  exact ⟨Circle.joined_projection hA.1 hB hC rfl K₀,
    Circle.joined_difference hk hA.1 hB hC hD.1 rfl
      ((congrArg Prod.fst hA.2).trans (congrArg Prod.fst hD.2).symm) (congrArg Prod.snd hD.2).symm⟩

end Physical

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
