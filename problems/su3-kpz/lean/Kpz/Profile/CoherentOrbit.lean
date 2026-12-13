import Kpz.Profile.ScatterHaar
import Kpz.Profile.ScatterTransport
import Kpz.Profile.ScatterDisplacement

/-!
# Invariant probability on one Grassmannian

The orbit of a plane under the unitary group is compact. It is also
open in the space of all projections, by the local transport theorem.
This permits a continuous extension of coherent states from one rank to
the full space, while the invariant law remains supported on that rank.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory Kpz.CurrentBound Set
open scoped Matrix.Norms.L2Operator Topology

namespace Kpz.Profile.Scatter

variable (d : Type) [Fintype d] [DecidableEq d] [Nonempty d]

def normalizedRotations : Measure (unitaryGroup d ℂ) :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

instance normalizedRotations_prob : IsProbabilityMeasure (normalizedRotations d) where
  measure_univ := by
    unfold normalizedRotations
    exact Measure.haarMeasure_self

instance normalizedRotations_haar : (normalizedRotations d).IsHaarMeasure := by
  unfold normalizedRotations
  infer_instance

variable {d} (P : Plane d)

def orbitMap (u : unitaryGroup d ℂ) := rotatePlane u P

lemma orbitMap_continuous : Continuous (orbitMap P) := by
  have hu : Continuous (fun u : unitaryGroup d ℂ => u.val) := continuous_subtype_val
  have hp : Continuous (fun _ : unitaryGroup d ℂ => P.val) := continuous_const
  exact ((hu.matrix_mul hp).matrix_mul hu.matrix_conjTranspose).subtype_mk _

def orbit := Set.range (orbitMap P)

lemma orbit_id : P ∈ orbit P := by
  refine ⟨1, ?_⟩
  apply Subtype.ext
  change rotate 1 P.val = P.val
  simp [rotate]

lemma orbit_closed : IsClosed (orbit P) :=
  (isCompact_range (orbitMap_continuous P)).isClosed

lemma orbit_open : IsOpen (orbit P) := by
  apply isOpen_iff_mem_nhds.mpr
  intro Q hQ
  have hc : Continuous (fun R : Plane d => hn (Q.val - R.val)) :=
    continuous_hn (continuous_const.sub continuous_subtype_val)
  have he : hn (Q.val - Q.val) < 1 := by simp [hn]
  filter_upwards [(isOpen_lt hc continuous_const).mem_nhds he] with R hR
  obtain ⟨u, hu⟩ := hQ
  obtain ⟨w, hw, _⟩ := transport Q R hR
  refine ⟨w * u, ?_⟩
  change rotatePlane u P = Q at hu
  change rotatePlane (w * u) P = R
  rw [rotatePlane_mul, hu, hw]

open Classical in
def retract (Q : Plane d) := if Q ∈ orbit P then Q else P

lemma retract_mem (Q : Plane d) : retract P Q ∈ orbit P := by
  unfold retract
  split
  · assumption
  exact orbit_id P

lemma retract_of_mem {Q : Plane d} (h : Q ∈ orbit P) : retract P Q = Q := by
  simp [retract, h]

lemma retract_continuous : Continuous (retract P) := by
  apply continuous_iff_continuousAt.mpr
  intro Q
  by_cases hQ : Q ∈ orbit P
  · apply (continuousAt_id (x := Q)).congr_of_eventuallyEq
    filter_upwards [(orbit_open P).mem_nhds hQ] with R hR
    exact retract_of_mem P hR
  apply (continuousAt_const (y := P)).congr_of_eventuallyEq
  filter_upwards [(orbit_closed P).isOpen_compl.mem_nhds hQ] with R hR
  exact ite_eq_right (show R ∉ orbit P from hR)

/-- Uniform measure on the orbit of P. -/
def orbitLaw : Measure (Plane d) := (normalizedRotations d).map (orbitMap P)

instance orbitLaw_prob : IsProbabilityMeasure (orbitLaw P) := by
  unfold orbitLaw
  infer_instance

lemma orbitLaw_supported : ∀ᵐ Q ∂orbitLaw P, Q ∈ orbit P :=
  ae_map_mem_range (orbit_closed P).measurableSet (orbitMap_continuous P).aemeasurable

lemma orbitLaw_invariant (u : unitaryGroup d ℂ) :
    MeasurePreserving (rotatePlane u) (orbitLaw P) (orbitLaw P) := by
  have hm : Measurable (rotatePlane u) :=
    (continuous_rotatePlane.comp (continuous_const.prodMk continuous_id)).measurable
  have hf := (orbitMap_continuous P).measurable
  have h := measurePreserving_mul_left (normalizedRotations d) u
  refine ⟨hm, ?_⟩
  unfold orbitLaw
  rw [Measure.map_map hm hf]
  have he : rotatePlane u ∘ orbitMap P = orbitMap P ∘ (fun w => u * w) :=
    funext fun w => (rotatePlane_mul u w P).symm
  rw [he, ← Measure.map_map hf h.measurable, h.map_eq]

end Kpz.Profile.Scatter
