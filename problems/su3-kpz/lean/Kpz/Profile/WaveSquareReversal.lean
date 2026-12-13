import Kpz.Profile.WaveSquareExchange
import Kpz.Profile.WaveSquarePhysical

/-!
# Reciprocal symmetry of the finite-colour kernel

Reversal reflects the rapidities of each list and reverses its order.
Neither operation changes the duration. On the square the two incoming
laws can then be interchanged, giving the symmetry at finite colour.
-/

noncomputable section

open Matrix Filter Metric MeasureTheory ProbabilityTheory Kpz.Profile.Scatter
open scoped Topology ComplexConjugate Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square Square.Disk

variable {n k : ℕ} [NeZero n] {u x b t : ℝ} {T : Bool → ℝ}
  {ν : ProbabilityMeasure (Table n)}

namespace Rail

variable {ι : Type} {L : List ι} {s : ι → RowLabel} {R : ℝ}

def mirror (b : ℝ) (s : ι → RowLabel) (i : ι) : RowLabel :=
  ⟨-((s i).v-b),(s i).r,(s i).positive⟩

lemma mirror_time (n : ℕ) (s : ι → RowLabel) (b : ℝ) (L : List ι) :
    duration n (mirror b s) L.reverse = duration n s L := by
  simp [duration,mirror,List.map_reverse]

lemma mirror_angle (v r : ℝ) (z : ℂ) : angle (-v) r z = -angle v r (-z) := by
  have hv : vector v (-z) = -vector (-v) z := by simp [vector,neg_div]
  simp [angle,hv,Disk.ratio]

omit [NeZero n] in
lemma mirror_path (hr : radius s b R L) {z : ℂ} (hz : ‖z‖ ≤ R) (p : ι → Plane (Fin n)) :
    (path s b L p (-conj z))ᴴ = path (mirror b s) 0 L.reverse p z := by
  change (OrbitWord.run L (fun i => angle ((s i).v-b) (s i).r (-conj z)) p)ᴴ = _
  rw [OrbitWord.adjoint]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i hi
  have hc := (hr i (List.mem_reverse.mp hi)).conjugate (z := -z) (by rwa [norm_neg])
  simp only [mirror,sub_zero,mirror_angle,← hc,map_neg]

lemma Shrinks.mirror {σ : ℕ → Type} {s : ∀ j, σ j → RowLabel}
    {L : ∀ j, List (σ j)} (h : Shrinks s b L) :
    Shrinks (fun j => Rail.mirror b (s j)) 0 (fun j => (L j).reverse) := by
  intro ε hε
  filter_upwards [h ε hε] with j hj i hi
  simpa only [Rail.mirror,sub_zero,abs_neg] using hj i (List.mem_reverse.mp hi)

end Rail

theorem Mesh.reversed_moments (m : Mesh n u x) (e : Bool)
    (s : Fin k → Bool) (i : Fin k → Channel n) :
    Tendsto (fun j => ∫ p, monomial s i ((Table.exchange (m.snapshot j p)).grid e)
      ∂ArrayLaw n (Fin (m.P j).count))
      atTop (𝓝 (target n (length u x (!e)) s i)) := by
  have hs := m.shrinks (!e)
  refine (hs.mirror.mixed (fun j => List.nodup_reverse.mpr (m.fine j (!e)).nodup)
    (fun j => (Rail.mirror_time _ _ _ _).trans (m.duration_eq j (!e))) s
    (fun l => Disk.probe (i l).1) (fun l => (i l).2.1) (fun l => (i l).2.2)).congr' ?_
  filter_upwards [Rail.reach_large 1,hs.disk 1] with j hj hd
  apply integral_congr_ae
  filter_upwards [array_lines] with p hp
  apply Finset.prod_congr rfl
  intro l _
  let z := Disk.probe (i l).1
  have hz : ‖z‖ ≤ 1 := probe_le _
  have hz' : ‖-conj z‖ ≤ Rail.reach j := by
    rw [norm_neg,Complex.norm_conj]
    exact hz.trans hj.le
  have hu := m.snapshot_unit hp (!e) hz' (by simp [z,Disk.probe])
  have he : ((Table.exchange (m.snapshot j p)).grid e (i l) : ℂ) =
      Rail.path (Rail.mirror (rapidity (!e)) (m.P j).s) 0 (m.labels j (!e)).reverse p z
        (i l).2.1 (i l).2.2 := by
    rw [Table.grid,Table.exchange_read,m.snapshot_read j p (!e) false hz',
      ← Rail.mirror_path hd hz p]
    apply project_eq
    apply bounded_entry
    rw [conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp hu
  exact congrArg (Word.signed (s l)) he.symm

theorem SquareLaw.exchange (h : SquareLaw T ν) (hT : ∀ e, 0 ≤ T e) :
    SquareLaw (fun e => T (!e)) (ν.map Table.exchange) := by
  obtain ⟨v,y,rfl,⟨m⟩⟩ := Mesh.exists_of_time n hT
  refine m.image h Table.continuous_exchange (fun _ hA => hA.exchange)
    ?_ (fun e _ s i => m.reversed_moments e s i)
  rw [Table.exchange_edge,Table.exchange_edge]
  exact h.independent.symm.comp (Table.continuous_bundle _ _).measurable
    (Table.continuous_bundle _ _).measurable

namespace Physical

theorem exchange (n : ℕ) [NeZero n] (ht : 0 ≤ t) :
    (law n t).map Table.exchange = law n t :=
  ((square n ht).exchange (fun _ => ht)).unique (square n ht)

theorem reciprocal (n : ℕ) [NeZero n] (ht : 0 ≤ t) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    kernel n t (a,b) = kernel n t (a⁻¹,b⁻¹) := by
  let μ := (law n t : Measure (Table n))
  have hf := (square n ht).factored
  calc
    _ = ∫ A, Table.observation 1 (a,b) A ∂μ := by
      apply integral_congr_ae
      filter_upwards [hf] with A hA
      rw [Table.observation,hA.back]
    _ = ∫ A, Table.observation 1 (a,b) (Table.exchange A) ∂μ := by
      rw [← integral_map Table.continuous_exchange.aemeasurable
        (Table.observation_continuous _ _).aestronglyMeasurable]
      exact congrArg (fun ρ : ProbabilityMeasure (Table n) =>
        ∫ A, Table.observation 1 (a,b) A ∂(ρ : Measure (Table n))) (exchange n ht).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hf] with A hA
      simp only [Table.observation,← hA.exchange.back,hA.exchange_loop ha,hA.exchange_loop hb]

theorem conjugate (n : ℕ) [NeZero n] (ht : 0 ≤ t) (a b : ℂ) :
    conj (kernel n t (b,a)) = kernel n t (conj a,conj b) := by
  unfold kernel kernelMean
  rw [← integral_conj]
  exact integral_congr_ae ((square n ht).factored.mono fun _ hA => hA.star_pair _ _ _)

end Physical

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
