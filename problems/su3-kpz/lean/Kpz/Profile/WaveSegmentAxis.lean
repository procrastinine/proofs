import Kpz.Profile.WaveSegmentTest
import Kpz.Profile.WaveSquareAxisLaw
import Kpz.Profile.WaveSquarePassage

/-!
# A diagonal moment under the physical marginal
-/

noncomputable section

open Matrix Real MeasureTheory Filter Kpz.Profile.Scatter
open scoped Topology Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne


open Square Square.Rotation Groups


namespace Rail


open Square.Disk Square.Disk.Table

variable {n : ℕ} [NeZero n] {t u x C : ℝ} {ν : ProbabilityMeasure (Table n)}

lemma edge_moment (m : Mesh n u x) (h : SquareLaw (Mesh.length u x) ν) (hn : 1 < n)
    (U : Rotation.Group n) (j : Fin n) (z : ℂ) (q : ℕ)
    (hc : rate j (2*q) z < C) :
    let f := fun B : Edge n => test U j q (value B z)
    Integrable f (ν.map (Table.edge false false) : Measure (Edge n)) ∧
      (∫ B, f B ∂(ν.map (Table.edge false false) : Measure (Edge n))) ≤
        exp (C*Mesh.length u x false) := by
  intro f
  let e := Table.edge (n:=n) false false
  have he := edge_continuous (n:=n) false false
  have hf : Continuous f := (test_continuous U j q).comp (fixed_value z)
  let μ := fun i => ((m.law i).map e : Measure (Edge n))
  have hb : ∀ᶠ i in atTop, Integrable f (μ i) ∧
      (∫ B, f B ∂μ i) ≤ exp (C*Mesh.length u x false) := by
    filter_upwards [(m.shrinks false).moment hn j U z (p := 2*q) (by positivity) hc
      (fun i => (m.fine i false).nodup),reach_large ‖z‖] with i hi hz
    let a := e ∘ m.snapshot i
    have hm : MeasurePreserving a (ArrayLaw n (Fin (m.P i).count)) (μ i) :=
      (show MeasurePreserving e (m.law i : Measure (Table n)) (μ i) from
        ⟨he.measurable,rfl⟩).comp (m.physical i)
    have hd (p : m.Sample i) :
        f (a p) ≤ exp (2*q*growth U j
          (path (m.P i).s (rapidity false) (m.labels i false) p z)) := by
      change test U j q ((m.snapshot i p).read false false z) ≤ _
      rw [m.snapshot_read i p false false hz.le]
      exact test_le U j q (path_det p z)
    have hi' : Integrable (f ∘ a) (ArrayLaw n (Fin (m.P i).count)) :=
      hi.1.mono' (hf.measurable.comp hm.measurable).aestronglyMeasurable
        (ae_of_all _ fun p => (Real.norm_of_nonneg (test_nonneg U j q _)).le.trans (hd p))
    refine ⟨(hm.integrable_comp hf.aestronglyMeasurable).mp hi',?_⟩
    rw [← hm.map_eq,integral_map hm.aemeasurable hf.aestronglyMeasurable,
      ← m.duration_eq i false]
    exact (integral_mono hi' hi.1 hd).trans hi.2
  exact weak_moment ((ProbabilityMeasure.continuous_map he).continuousAt.tendsto.comp
    (m.converge h)) hf (fun _ => test_nonneg _ _ _ _)
      (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

theorem axis_moment (hn : 1 < n) (ht : 0 ≤ t) (U : Rotation.Group n)
    (j : Fin n) (z : ℂ) (q : ℕ) :
    let f := fun B : Edge n => exp (2*q*growth U j (value B z))
    Integrable f (axisLaw n t) ∧
      (∫ B, f B ∂axisLaw n t) ≤ exp (rate j (2*q) z * t) := by
  intro f
  let g := fun B : Edge n => test U j q (value B z)
  have he : g =ᵐ[axisLaw n t] f :=
    (axis_rowLaw n ht).special.mono fun B hB => test_eq U j q (hB.det z)
  obtain ⟨v,y,hy,⟨m⟩⟩ := Mesh.exists_of_time n (T := fun _ => t) (fun _ => ht)
  have h : SquareLaw (Mesh.length v y) (Physical.law n t) := by
    rw [hy]
    exact Physical.square n ht
  have hb (C : ℝ) (hC : rate j (2*q) z < C) :
      Integrable g (axisLaw n t) ∧ (∫ B, g B ∂axisLaw n t) ≤ exp (C*t) := by
    have ha := edge_moment m h hn U j z q hC
    rw [hy] at ha
    exact ha
  refine ⟨(hb _ (lt_add_one _)).1.congr he,?_⟩
  rw [← integral_congr_ae he]
  have hc : Continuous (fun C : ℝ => exp (C*t)) := by fun_prop
  apply ge_of_tendsto (hc.continuousWithinAt (x:=rate j (2*q) z) (s:=Set.Ioi (rate j (2*q) z)))
  filter_upwards [self_mem_nhdsWithin] with C hC
  exact (hb _ hC).2

end Rail

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
