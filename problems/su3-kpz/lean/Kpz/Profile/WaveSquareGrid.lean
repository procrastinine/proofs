module

public import Kpz.Profile.WaveSquareUniqueness
public import Kpz.Profile.WaveSquareClip
public import Kpz.Profile.WaveSquareIsometry
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Real measurements determine the entire factorization

The two incoming edges are unitary on the real axis, so their entries on
a sequence accumulating at zero take values in a compact disk. Analytic
continuation and uniqueness determine all four edges. The Lusin–Souslin
theorem turns this injectivity into uniqueness of probability laws.
-/

@[expose] public section

noncomputable section

open Matrix Set Metric Filter MeasureTheory
open scoped Topology ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk

abbrev UnitDisk := closedBall (0:ℂ) 1

def project (z : ℂ) : UnitDisk :=
  ⟨clip 1 z,mem_closedBall_zero_iff.mpr ((clip_le one_pos z).trans (min_le_left _ _))⟩

lemma project_continuous : Continuous project :=
  (clip_continuous one_pos).subtype_mk _

lemma project_eq {z : ℂ} (h : ‖z‖ ≤ 1) : (project z : ℂ) = z := clip_id one_pos h

lemma bounded_entry {n : ℕ} {U : MatrixAt n} (h : Uᴴ * U = 1) (a b : Fin n) :
    ‖U a b‖ ≤ 1 := by
  have hh := (columns_orthonormal.mp h).norm_eq_one b
  have hn : ∑ i, ‖U a b‖^2 * (if i = a then 1 else 0) ≤ ∑ i, ‖U i b‖^2 := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i = a
    · simp [hi]
    · simp [hi]
  have he : ∑ i, ‖U i b‖^2 = 1 := by
    change ∑ i, ‖(U.col b) i‖^2 = 1
    rw [← EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (U.col b)),hh,one_pow]
  rw [he] at hn
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hn
  nlinarith

abbrev Channel (n : ℕ) := ℕ × Fin n × Fin n

def probe (k : ℕ) : ℂ := ((1/((k:ℝ)+1):ℝ):ℂ)

lemma probe_ext {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (he : ∀ k, f (probe k) = g (probe k)) : f = g := by
  have hl : Tendsto probe atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using! Complex.continuous_ofReal.continuousAt.tendsto.comp
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hs : (0:ℂ) ∈ closure ({z | f z = g z} \ {0}) :=
    mem_closure_of_tendsto hl (.of_forall fun k =>
      ⟨he k,show probe k ≠ 0 from Complex.ofReal_ne_zero.mpr (by positivity)⟩)
  have ha := (hf.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_mem_closure
    (hg.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ _) hs
  exact funext fun z => ha (mem_univ z)

namespace Table

variable {n : ℕ} {A B : Table n}

def grid (A : Table n) (e : Bool) (i : Channel n) : UnitDisk :=
  project (A.read e false (probe i.1) i.2.1 i.2.2)

lemma continuous_grid : Continuous (grid (n := n)) := by
  apply continuous_pi
  intro e
  apply continuous_pi
  rintro ⟨k,a,c⟩
  exact project_continuous.comp ((continuous_at e false (probe k)).matrix_elem a c)

lemma Factorization.grid_eq (h : A.Factorization) (e : Bool) (k : ℕ) (a c : Fin n) :
    (A.grid e (k,a,c) : ℂ) = A.read e false (probe k) a c := by
  have he := h.reflect e false (probe k)
  rw [show conj (probe k) = probe k from Complex.conj_ofReal _] at he
  exact project_eq (bounded_entry he a c)

theorem injective_grid : InjOn (grid (n := n)) {A | A.Factorization} := by
  intro A hA B hB he
  have ha : A.Factorization := hA
  have hb : B.Factorization := hB
  have hu (e : Bool) : A.read e false = B.read e false := by
    funext z
    ext a c
    apply congrFun (probe_ext (ha.entire.entry e false a c)
      (hb.entire.entry e false a c) ?_) z
    intro k
    rw [← ha.grid_eq,← hb.grid_eq,he]
  exact ha.unique hb (hu false) (hu true)

theorem closed : IsClosed {A : Table n | A.Factorization} := by
  apply IsSeqClosed.isClosed
  intro u A hu ht
  change ∀ j, (u j).Factorization at hu
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    exact differentiableOn_univ.mp
      ((Table.tendsto ht i).tendstoLocallyUniformlyOn.differentiableOn
        (.of_forall fun j => ((hu j).entire i).differentiableOn) isOpen_univ)
  · intro e o
    exact (isClosed_eq (continuous_at e o 0) continuous_const).mem_of_tendsto ht
      (.of_forall fun j => (hu j).origin e o)
  · intro e o z
    exact (isClosed_eq ((continuous_at e o (conj z)).matrix_conjTranspose.matrix_mul
      (continuous_at e o z)) continuous_const).mem_of_tendsto ht
        (.of_forall fun j => (hu j).reflect e o z)
  · intro e o z
    exact (isClosed_eq (continuous_at e o z).matrix_det continuous_const).mem_of_tendsto ht
      (.of_forall fun j => (hu j).det e o z)
  · intro z hz
    exact (isClosed_eq ((continuous_at false false z).matrix_mul
      (continuous_at true false (localize 1 z))) ((continuous_at true true
        (localize 1 z)).matrix_mul (continuous_at false true z))).mem_of_tendsto ht
      (.of_forall fun j => (hu j).balance z hz)

theorem grid_law {μ ν : Measure (Table n)}
    (hμ : ∀ᵐ x ∂μ, x.Factorization) (hν : ∀ᵐ x ∂ν, x.Factorization)
    (he : μ.map grid = ν.map grid) : μ = ν := by
  ext s hs
  let V := {A : Table n | A.Factorization}
  let t := grid '' (s ∩ V)
  have ht : MeasurableSet t := (hs.inter closed.measurableSet).image_of_measurable_injOn
    continuous_grid.measurable (injective_grid.mono inter_subset_right)
  have eq (ρ : Measure (Table n)) (h : ∀ᵐ x ∂ρ, x.Factorization) : ρ s = ρ.map grid t := by
    rw [Measure.map_apply continuous_grid.measurable ht]
    apply measure_congr
    filter_upwards [h] with A hA
    exact ⟨fun ha => ⟨A,⟨ha,hA⟩,rfl⟩,fun ⟨B,hB,hg⟩ =>
      (injective_grid hB.2 hA hg) ▸ hB.1⟩
  rw [eq μ hμ,eq ν hν,he]

end Table

end Kpz.Profile.UniformColour.Certificate.Square.Disk
