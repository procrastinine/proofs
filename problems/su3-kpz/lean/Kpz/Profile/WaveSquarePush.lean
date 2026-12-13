import Kpz.Profile.WaveSquareShiftMoments
import Kpz.Profile.WaveSquareDistribution
import Kpz.Profile.WaveSquareExistence

/-!
# Changes of variables for a square law

It is enough to check the incoming moments on an approximating mesh.
Independence is preserved when the two input coordinates change
separately. The outgoing curves are then determined automatically.
-/

noncomputable section

open Matrix Filter Metric MeasureTheory ProbabilityTheory Kpz.Profile.Scatter
open scoped Topology ComplexConjugate Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square Square.Disk

variable {n : ℕ} [NeZero n] {u x : ℝ} {T V : Bool → ℝ}
  {ν : ProbabilityMeasure (Table n)}

namespace Mesh

theorem exists_of_time (n : ℕ) [NeZero n] (h : ∀ e, 0 ≤ T e) :
    ∃ v x, length v x = T ∧ Nonempty (Mesh n v x) := by
  obtain ⟨v,x,hl,hr⟩ := coordinates (h false) (h true)
  exact ⟨v,x,by funext e; cases e; exact hl; exact hr,
    exists_of_lengths n ((h false).trans hl.symm.le) ((h true).trans hr.symm.le)⟩

variable (m : Mesh n u x)

lemma shrinks (e : Bool) :
    Rail.Shrinks (fun j => (m.P j).s) (rapidity e) (fun j => m.labels j e) := by
  cases e
  · exact m.incoming.1
  exact m.incoming.2

lemma snapshot_unit {j : ℕ} {p : m.Sample j} (hp : ∀ i, IsLine (p i))
    (e : Bool) {a : ℂ} (ha : ‖a‖ ≤ Rail.reach j) (hr : conj a = a) :
    let X := Rail.path (m.P j).s (rapidity e) (m.labels j e) p a
    Xᴴ * X = 1 := by
  have hu := Rail.reflect ((m.fine j e).disk (show Rail.reach j ≤ _ by
    linarith [Rail.reach_pos j])) hp ha
  rw [hr] at hu
  exact hu

theorem image (h : SquareLaw (length u x) ν) {f : Table n → Table n} (hc : Continuous f)
    (ha : ∀ A : Table n, A.Factorization → (f A).Factorization)
    (hi : IndepFun (Table.edge false false ∘ f) (Table.edge true false ∘ f)
      (ν : Measure (Table n)))
    (ht : ∀ e : Bool, ∀ k : ℕ, ∀ (s : Fin k → Bool) (i : Fin k → Channel n),
      Tendsto (fun j => ∫ p, monomial s i ((f (m.snapshot j p)).grid e)
        ∂ArrayLaw n (Fin (m.P j).count)) atTop (𝓝 (target n (V e) s i))) :
    SquareLaw V (ν.map f) := by
  have hp : MeasurePreserving f (ν : Measure (Table n)) (ν.map f) :=
    ⟨hc.measurable,rfl⟩
  refine ⟨(ae_map_iff hc.aemeasurable Table.closed.measurableSet).mpr
    (h.factored.mono ha),?_,?_⟩
  · have hg := (Table.edge_continuous (n := n) false false).measurable
    have hk := (Table.edge_continuous (n := n) true false).measurable
    unfold Table.Starts
    rw [indepFun_iff_map_prod_eq_prod_map_map hg.aemeasurable hk.aemeasurable,
      ← hp.map_eq,Measure.map_map (hg.prodMk hk) hc.measurable,
      Measure.map_map hg hc.measurable,Measure.map_map hk hc.measurable]
    exact hi.map_prod_eq_prod_map_map (hg.comp hc.measurable).aemeasurable
      (hk.comp hc.measurable).aemeasurable
  intro e k s i
  let g := BoundedContinuousFunction.mkOfCompact
    (⟨monomial s i,continuous_monomial s i⟩ : C((Channel n → UnitDisk),ℂ))
  let G := g.compContinuous (⟨Table.side e ∘ f,(Table.side_continuous e).comp hc⟩ :
    C(Table n,(Channel n → UnitDisk)))
  have hm : Continuous (fun A : Table n => monomial s i (A.grid e)) :=
    (continuous_monomial s i).comp (Table.side_continuous (n := n) e)
  rw [← hp.map_eq,integral_map hc.measurable.aemeasurable hm.aestronglyMeasurable]
  refine tendsto_nhds_unique
    ((ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp (m.converge h) G)
    ((ht e k s i).congr' ?_)
  filter_upwards with j
  rw [← (m.physical j).map_eq,integral_map (m.snapshot_measurable j).aemeasurable
    G.continuous.aestronglyMeasurable]
  rfl

end Mesh

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
