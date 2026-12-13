import Kpz.Profile.WaveSquareSupported
import Kpz.Profile.WaveSquareIncoming

/-!
# Input laws at a finite number of real arguments

For a refining mesh the finite circles eventually include the real grid,
where all factors are unitary. Thus the compact mixed moments are the
ordinary finite-rail moments. The input and output edges are independent
within each ordering, even though the two orderings are coupled.
-/

noncomputable section

open Matrix Filter Metric MeasureTheory ProbabilityTheory Kpz.Profile.Scatter Kpz.Lax
open scoped Topology ENNReal ComplexConjugate Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square Square.Disk

variable {n k : ℕ} [NeZero n] {u x : ℝ}

private lemma push_independent {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure X}
    [IsProbabilityMeasure ν] {F : Ω → X} {a b : X → Y} (h : MeasurePreserving F μ ν)
    (ha : Measurable a) (hb : Measurable b) (hi : IndepFun (a ∘ F) (b ∘ F) μ) :
    IndepFun a b ν := by
  rw [indepFun_iff_map_prod_eq_prod_map_map ha.aemeasurable hb.aemeasurable,
    ← h.map_eq,Measure.map_map (ha.prodMk hb) h.measurable,
    Measure.map_map ha h.measurable,Measure.map_map hb h.measurable]
  exact hi.map_prod_eq_prod_map_map (ha.comp h.measurable).aemeasurable
    (hb.comp h.measurable).aemeasurable

def target (n : ℕ) [NeZero n] (t : ℝ) (s : Fin k → Bool) (i : Fin k → Channel n) : ℂ :=
  Word.limiting n s (fun l => Complex.I * Disk.probe (i l).1)
    (((n:ℝ)+1)*t) (fun l => (i l).2.1) (fun l => (i l).2.2)

namespace Mesh

variable (m : Mesh n u x)

lemma snapshot_edge (j : ℕ) (e o : Bool) (p : m.Sample j) :
    Table.edge e o (m.snapshot j p) =
      fun i => (m.fine j e).curve (m.source j o p) i.1 i.2 := rfl

lemma edge_measurable (j : ℕ) (e : Bool) :
    Measurable (fun p : m.Sample j => fun i : Fin n × Fin n => (m.fine j e).curve p i.1 i.2) :=
  Measurable.of_eval fun i => (m.fine j e).measurable i.1 i.2

lemma edge_congr (j : ℕ) (e : Bool) (p q : m.Sample j)
    (hp : ∀ i ∈ m.labels j e, p i = q i) :
    (fun i : Fin n × Fin n => (m.fine j e).curve p i.1 i.2) =
      fun i => (m.fine j e).curve q i.1 i.2 := by
  funext i
  apply ContinuousMap.ext
  intro z
  have he (w : ℂ) : Rail.path (m.P j).s (rapidity e) (m.labels j e) p w =
      Rail.path (m.P j).s (rapidity e) (m.labels j e) q w :=
    congrArg List.prod (List.map_congr_left (fun i hi => by rw [hp i hi]))
  exact congrArg (fun M => M i.1 i.2) (he (clip (Rail.reach j) z))

theorem independent (j : ℕ) (o : Bool) :
    IndepFun (Table.edge (n := n) false o) (Table.edge true o) (m.law j : Measure (Table n)) := by
  refine push_independent (m.physical j)
    (Table.edge_continuous false o).measurable (Table.edge_continuous true o).measurable ?_
  let A (e : Bool) := fun p : m.Sample j =>
    fun i : Fin n × Fin n => (m.fine j e).curve p i.1 i.2
  let ρ := ArrayLaw n (Fin (m.P j).count)
  have hi : IndepFun (A false) (A true) ρ :=
    independent_sublists (m.edge_measurable j false) (m.edge_measurable j true)
      (m.edge_congr j false) (m.edge_congr j true)
      (fun _ hL hM => (List.nodup_append.mp (m.P j).rect.distinct).2.2 _ hL _ hM rfl)
  change IndepFun (A false ∘ m.source j o) (A true ∘ m.source j o) ρ
  have hh := m.source_preserving j o
  rw [indepFun_iff_map_prod_eq_prod_map_map
    ((m.edge_measurable j false).comp hh.measurable).aemeasurable
    ((m.edge_measurable j true).comp hh.measurable).aemeasurable]
  have hf : Measurable (A false) := m.edge_measurable j false
  have hg : Measurable (A true) := m.edge_measurable j true
  change ρ.map ((fun p => (A false p,A true p)) ∘ m.source j o) = _
  rw [← Measure.map_map (hf.prodMk hg) hh.measurable,
    ← Measure.map_map hf hh.measurable,← Measure.map_map hg hh.measurable,
    show ρ.map (m.source j o) = ρ from hh.map_eq]
  exact hi.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable

lemma probe_le (r : ℕ) : ‖Disk.probe r‖ ≤ 1 := by
  unfold Disk.probe
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
    div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) r]

theorem tests (e : Bool) (s : Fin k → Bool) (i : Fin k → Channel n) :
    Tendsto (fun j => ∫ A : Table n, monomial s i (A.grid e) ∂(m.law j : Measure (Table n)))
      atTop (𝓝 (target n (length u x e) s i)) := by
  have hh : Rail.Shrinks (fun j => (m.P j).s) (rapidity e) (fun j => m.labels j e) := by
    cases e
    · exact m.incoming.1
    · exact m.incoming.2
  refine (hh.mixed (fun j => (m.fine j e).nodup) (fun j => m.duration_eq j e)
    s (fun l => Disk.probe (i l).1) (fun l => (i l).2.1) (fun l => (i l).2.2)).congr' ?_
  filter_upwards [Rail.reach_large 1] with j hj
  have hc := (continuous_monomial s i).comp (Table.side_continuous e)
  rw [← (m.physical j).map_eq,integral_map (m.snapshot_measurable j).aemeasurable
    (f := fun A : Table n => monomial s i (A.grid e)) hc.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [array_lines] with p hp
  apply Finset.prod_congr rfl
  intro l _
  let z := Disk.probe (i l).1
  have hz : ‖z‖ ≤ Rail.reach j := (probe_le _).trans hj.le
  have ha := Rail.reflect ((m.fine j e).disk (show Rail.reach j ≤ _ by linarith)) hp hz
  rw [show conj z = z from Complex.conj_ofReal _] at ha
  have he : ((m.snapshot j p).grid e (i l) : ℂ) =
      Rail.path (m.P j).s (rapidity e) (m.labels j e) p z (i l).2.1 (i l).2.2 := by
    unfold Table.grid
    rw [m.snapshot_read j p e false hz]
    exact project_eq (bounded_entry ha _ _)
  exact congrArg (Word.signed (s l)) he.symm

end Mesh

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
