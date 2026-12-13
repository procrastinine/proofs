import Kpz.Profile.WaveSquarePush
import Kpz.Profile.WaveSquareObservationLimit

/-!
# A balanced rectangle has the equal-duration kernel

The dilation rescales the two durations reciprocally. Its trace
identity applies before taking expectations, so the reference point of
the finite products need not be moved in the approximation.
-/

noncomputable section

open Matrix Filter Metric MeasureTheory ProbabilityTheory Kpz.Profile.Scatter
open scoped Topology ComplexConjugate Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square Square.Disk

variable {n k : ℕ} [NeZero n] {u x q : ℝ} {T : Bool → ℝ}
  {ν : ProbabilityMeasure (Table n)}

omit [NeZero n] in
private lemma adjust_unit {X U : MatrixAt n} (hX : Xᴴ * X = 1) (hU : Uᴴ * U = 1)
    (e : Bool) : (adjust e X U)ᴴ * adjust e X U = 1 := by
  cases e
  · change (Uᴴ * X)ᴴ * (Uᴴ * X) = _
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc U Uᴴ,mul_eq_one_comm.mp hU,Matrix.one_mul,hX]
  change (X * Uᴴ)ᴴ * (X * Uᴴ) = _
  rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc Xᴴ X,hX,Matrix.one_mul,mul_eq_one_comm.mp hU]

theorem Mesh.shift_moments (m : Mesh n u x) (hq : 0 < q)
    (e : Bool) (s : Fin k → Bool) (i : Fin k → Channel n) :
    Tendsto (fun j => ∫ p, monomial s i ((Table.rebase q (m.snapshot j p)).grid e)
      ∂ArrayLaw n (Fin (m.P j).count))
      atTop (𝓝 (target n (Disk.dilation q e ^ 2 * length u x e) s i)) := by
  refine ((m.shrinks e).recenter (fun j => (m.fine j e).nodup) (fun j => m.duration_eq j e)
    hq e s (fun l => Disk.probe (i l).1) (fun l => (i l).2.1)
    (fun l => (i l).2.2)).congr' ?_
  filter_upwards [Rail.reach_large (‖(base q e:ℂ)‖ + ‖(Disk.dilation q e:ℂ)‖)] with j hj
  apply integral_congr_ae
  filter_upwards [array_lines] with p hp
  apply Finset.prod_congr rfl
  intro l _
  let z := Disk.probe (i l).1
  have h₀ : ‖(base q e:ℂ)‖ ≤ Rail.reach j :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans hj.le
  have h₁ : ‖affine q e z‖ ≤ Rail.reach j := by
    unfold affine
    refine (norm_add_le _ _).trans ((add_le_add le_rfl ?_).trans hj.le)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (probe_le _)
  have hU := m.snapshot_unit hp e h₀ (Complex.conj_ofReal _)
  have hX := m.snapshot_unit hp e h₁ (by
    rw [← affine_conj,show conj z = z from Complex.conj_ofReal _])
  have hE : ((Table.rebase q (m.snapshot j p)).grid e (i l) : ℂ) =
      adjust e
        (Rail.path (m.P j).s (rapidity e) (m.labels j e) p (affine q e z))
        (Rail.path (m.P j).s (rapidity e) (m.labels j e) p (base q e))
        (i l).2.1 (i l).2.2 := by
    simp only [Table.grid,Table.rebase_read,Table.rebased,Bool.false_eq_true,ite_false,
      Table.shifted,Table.edge_value]
    rw [m.snapshot_read j p e false h₀,m.snapshot_read j p e false h₁]
    exact project_eq (bounded_entry (adjust_unit hX hU e) _ _)
  exact congrArg (Word.signed (s l)) hE.symm

theorem SquareLaw.rebase (h : SquareLaw T ν) (hT : ∀ e, 0 ≤ T e) (hq : 0 < q) :
    SquareLaw (fun e => Disk.dilation q e ^ 2 * T e) (ν.map (Table.rebase q)) := by
  obtain ⟨v,y,rfl,⟨m⟩⟩ := Mesh.exists_of_time n hT
  refine m.image h (Table.continuous_rebase q) (fun _ hA => hA.rebase hq)
    ?_ (fun e _ s i => m.shift_moments hq e s i)
  rw [Table.rebase_edge,Table.rebase_edge]
  exact h.independent.comp (Table.continuous_bundle _ _).measurable
    (Table.continuous_bundle _ _).measurable

theorem SquareLaw.kernel_change (h : SquareLaw T ν) (hq : 0 < q) :
    kernelMean ((ν.map (Table.rebase q)) : Measure (Table n)) (Table.loop 1) =
      kernelMean (ν : Measure (Table n)) (Table.loop q) := by
  funext p
  have hp := (Table.continuous_rebase (n := n) q).measurable
  have hf : ∀ᵐ A ∂((ν.map (Table.rebase q)) : Measure (Table n)), A.Factorization :=
    (ae_map_iff hp.aemeasurable Table.closed.measurableSet).mpr
      (h.factored.mono fun _ hA => hA.rebase hq)
  calc
    _ = ∫ A, Table.observation 1 p A ∂((ν.map (Table.rebase q)) : Measure (Table n)) := by
      apply integral_congr_ae
      filter_upwards [hf] with A hA
      rw [Table.observation,hA.back]
    _ = _ := by
      rw [ProbabilityMeasure.toMeasure_map,integral_map hp.aemeasurable
        (Table.observation_continuous 1 p).aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [h.factored] with A hA
      rw [Table.observation,← (hA.rebase hq).back,hA.rebase_pair]

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
