import Kpz.Profile.WaveSquarePush
import Kpz.Profile.WaveSquareRotor
import Kpz.Profile.WaveUniformRotated

/-!
# Rotational invariance of the first input

Conjugating every line along a finite path conjugates its whole
matrix product. This equality of probability laws passes to the limit
because conjugation is continuous for uniform convergence on compact sets.
-/

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory Kpz.Profile.Scatter
open scoped Topology Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square Square.Disk

variable {n : ℕ} [NeZero n] {ι : Type} {u x : ℝ} {T : Bool → ℝ}
  {ν : ProbabilityMeasure (Table n)}

lemma Rail.spin (U : unitaryGroup (Fin n) ℂ) (s : ι → RowLabel) (b : ℝ)
    (L : List ι) (p : ι → Plane (Fin n)) (z : ℂ) :
    path s b L (fun i => rotatePlane U (p i)) z = U.val * path s b L p z * U.valᴴ := by
  induction L with
  | nil =>
    simp only [path,List.map_nil,List.prod_nil,Matrix.mul_one]
    exact (mem_unitaryGroup_iff.mp U.property).symm
  | cons i L ih =>
    simp only [path,List.map_cons,List.prod_cons] at ih ⊢
    rw [patch_rotate,ih]
    have hu : U.valᴴ * U.val = 1 := mem_unitaryGroup_iff'.mp U.property
    rw [Matrix.mul_assoc _ U.valᴴ,← Matrix.mul_assoc U.valᴴ,← Matrix.mul_assoc U.valᴴ,
      hu,Matrix.one_mul]
    simp only [Matrix.mul_assoc]

lemma Mesh.spin_input (m : Mesh n u x) (j : ℕ) (e : Bool) (U : unitaryGroup (Fin n) ℂ) :
    (m.law j).map (Table.spin U.val ∘ Table.edge e false) =
      (m.law j).map (Table.edge e false) := by
  let F := fun p : m.Sample j => fun i => rotatePlane U (p i)
  have hr : MeasurePreserving F (ArrayLaw n (Fin (m.P j).count))
      (ArrayLaw n (Fin (m.P j).count)) :=
    measurePreserving_pi (fun _ => lineLaw n) (fun _ => lineLaw n)
      (fun _ => orbitLaw_invariant _ U)
  have he : (Table.spin U.val ∘ Table.edge e false) ∘ m.snapshot j =
      (Table.edge e false ∘ m.snapshot j) ∘ F := by
    funext p
    apply Table.edge_ext
    intro z
    exact (Rail.spin U (m.P j).s (rapidity e) (m.labels j e) p
      (clip (Rail.reach j) z)).symm
  apply ProbabilityMeasure.toMeasure_injective
  change (Measure.map _ _) = Measure.map _ _
  have hc := (Table.edge_continuous (n:=n) e false).measurable
  rw [← (m.physical j).map_eq,Measure.map_map
    ((Table.spin_continuous _).measurable.comp hc) (m.snapshot_measurable j),he,
    ← Measure.map_map (hc.comp (m.snapshot_measurable _)) hr.measurable,hr.map_eq,
    Measure.map_map hc (m.snapshot_measurable _)]

theorem SquareLaw.spin (h : SquareLaw T ν) (ht : ∀ e, 0 ≤ T e) (e : Bool)
    (U : unitaryGroup (Fin n) ℂ) :
    MeasurePreserving (Table.spin U.val)
      (Measure.map (Table.edge e false) (ν : Measure (Table n)))
      (Measure.map (Table.edge e false) (ν : Measure (Table n))) := by
  obtain ⟨v,y,rfl,⟨m⟩⟩ := Mesh.exists_of_time n ht
  have hc := Table.edge_continuous (n:=n) e false
  have hs := Table.spin_continuous U.val
  have he : ν.map (Table.spin U.val ∘ Table.edge e false) = ν.map (Table.edge e false) :=
    (isClosed_eq (ProbabilityMeasure.continuous_map (hs.comp hc))
      (ProbabilityMeasure.continuous_map hc)).mem_of_tendsto (m.converge h)
        (.of_forall fun j => m.spin_input j e U)
  refine ⟨hs.measurable,?_⟩
  rw [Measure.map_map hs.measurable hc.measurable]
  exact congrArg ProbabilityMeasure.toMeasure he

theorem SquareLaw.twists (h : SquareLaw T ν) (ht : ∀ e, 0 ≤ T e)
    {K₀ : Schur.Op Square.Circle.Space}
    (hk : ∀ i : ℤ, K₀ (Square.Circle.basis i) =
      if 0 ≤ i then Square.Circle.basis i else -(Square.Circle.basis i)) :
    Square.Cauchy.Twists (Square.Circle.rotor K₀) (ν : Measure (Table n)) :=
  Square.Circle.rotor_twists hk h.factored h.independent (h.spin ht false)

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
