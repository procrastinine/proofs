import Kpz.Profile.WaveMomentumComparison
import Kpz.Profile.ScatterClassicalExpectation

/-!
# The retained Poisson list for the static test

Only deterministic lists of separated row labels occur in the
isometry hypothesis. The law of the lists, the signed exponential and
integrability of the classical cost are then supplied by the classical
scattering calculation.
-/

noncomputable section

open Real Matrix Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace Kpz.Headline

open Kpz.Profile (RowLabel Sample sampleProduct sampleLaw joint_sampleProduct norm_sampleProduct)
open Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock.Data

namespace Static

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} {d : ℕ}
    {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {C : Cutoff} {B e N L : ℝ}

def stripWeight (C : Cutoff) (d : ℕ) (j : Fin 2) (e : ℝ) (z : ℝ × ℝ) :=
  continuumWeight C d j e z.1 z.2

lemma weights [NeZero d] [NeZero (d-1)] (w : Window C d B e N) :
    StripPair e B (stripWeight C d 0 e) (stripWeight C d 1 e) := by
  have hd := NeZero.one_le (n := d)
  have he := w.positive
  refine ⟨he,w.small.le.trans (by norm_num),zero_le_one.trans w.bounds.one,
    measurable_continuumWeight C hd 0 he,measurable_continuumWeight C hd 1 he,?_,?_⟩
  · intro z hz
    exact ⟨continuumWeight_zero C d 0 he hz z.2,continuumWeight_zero C d 1 he hz z.2⟩
  intro z _
  exact ⟨(w.bounds.bound 0 0).continuum_bound hd (height_pos _) he z.1 z.2,
    (w.bounds.bound 0 1).continuum_bound hd (height_pos _) he z.1 z.2⟩

/-- The loss from a deterministic pair of lists. The unused indices
in the ambient finite set have factor one. -/
def distance {n : ℕ} (F : Ω → Fin (d-1) → ℝ × ℝ → ℂ) (a : Fin n → Fin (d-1))
    (r : Fin n → RowLabel) (L M : List (Fin n)) (y : Ω) :=
  ‖1 - ∏ i : Fin n, let u := F y (a i) ((r i).r,(r i).v)
    if i ∈ L then u else if i ∈ M then conj u else (1:ℂ)‖^2

def Isometry [NeZero d] (D : Cut Ω) (F : Ω → Fin (d-1) → ℝ × ℝ → ℂ)
    (Q : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → Fin (d-1)) (r : Fin n → RowLabel) (L M : List (Fin n)),
    (L++M).Nodup → Function.Injective (fun i => (r i).v) → (∀ i, (r i).r ≤ 1) →
    Integrable (distance F a r L M) D.ν ∧
      (∫ y, distance F a r L M y ∂D.ν) = 2*planeCost (height ∘ a) Q L M r

lemma oriented_measurable
    (hm : ∀ i, Measurable (fun z : Ω × (ℝ × ℝ) => F z.1 i z.2)) :
    Measurable (fun z : Ω × Label d => oriented (F z.1) z.2) := by
  let g := fun v : Class d × (Ω × (ℝ × ℝ)) => oriented (F v.2.1) (v.1,v.2.2)
  have hg : Measurable g := by
    apply measurable_from_prod_countable_right
    rintro ⟨i,b⟩
    cases b
    · exact continuous_star.measurable.comp (hm i)
    exact hm i
  exact hg.comp ((measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

omit [MeasurableSpace Ω] in
lemma oriented_unit (hu : ∀ y i z, ‖F y i z‖ = 1) (y : Ω) (z : Label d) :
    ‖oriented (F y) z‖ = 1 := by
  unfold oriented
  split <;> simp [hu]

def retained (F : Ω → Fin (d-1) → ℝ × ℝ → ℂ) (A : Set (Mark d)) (y : Ω) :=
  retainedFactor A (oriented (F y) ∘ Prod.fst)

lemma retained_measurable
    (hm : ∀ i, Measurable (fun z : Ω × (ℝ × ℝ) => F z.1 i z.2))
    {A : Set (Mark d)} (ha : MeasurableSet A) : Measurable (Function.uncurry (retained F A)) := by
  let T := fun z : Ω × Mark d => oriented (F z.1) z.2.1
  have hm' : Measurable T := (oriented_measurable hm).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hs : MeasurableSet {z : Ω × Mark d | z.2 ∈ A} := measurable_snd ha
  have hq := ((hm'.sub (measurable_const (a := (1:ℂ)))).indicator hs).add
    (measurable_const (a := (1:ℂ)))
  convert hq using 1
  funext z
  by_cases hz : z.2 ∈ A <;> simp [Function.uncurry,retained,retainedFactor,T,hz]

omit [MeasurableSpace Ω] in
lemma retained_unit (hu : ∀ y i z, ‖F y i z‖ = 1) (A : Set (Mark d)) (y : Ω)
    (p : Mark d) : ‖retained F A y p‖ = 1 := by
  unfold retained
  by_cases hz : p ∈ A
  · rw [retainedFactor_eq _ hz]
    exact oriented_unit hu _ _
  rw [retainedFactor_omit _ hz,norm_one]

omit [MeasurableSpace Ω] in
lemma retained_distance {x t : ℝ} (he : 0 < e)
    (F : Ω → Fin (d-1) → ℝ × ℝ → ℂ) (s : Sample (Mark d)) (y : Ω) :
    let A := under (classicalRate C d e x t)
    ‖1-sampleProduct (retained F A y) s‖^2 =
      distance F (sampleMarks (fun z => z.1.1.1) s) (sampleMarks (label he) s)
        (positiveList A (forward d) s) (negativeList A (forward d) s) y := by
  intro A
  rw [distance,sampleProduct,← Fin.prod_univ_eq_prod_range]
  congr 3
  apply Finset.prod_congr rfl
  intro i _
  let z := s.2 i.val
  by_cases ha : z ∈ A
  · have hv : (label he z).v = z.1.2.2 := rfl
    have hr : (label he z).r = z.1.2.1 := (classical_label he ha).2.1
    have hz : z ∈ forward d ↔ z.1.1.2 = true := Iff.rfl
    rw [retained,retainedFactor_eq _ ha]
    simp only [Function.comp_apply,mem_positiveList,mem_negativeList,sampleMarks,oriented,← show
      z = s.2 i.val from rfl,ha,true_and,hz,hv,hr]
    cases z.1.1.2 <;> simp
  rw [retained,retainedFactor_omit _ ha]
  simp [mem_positiveList,mem_negativeList,show s.2 i.val ∉ A from ha]

variable [NeZero d] [NeZero (d-1)] {Q : Matrix (Fin d) (Fin d) ℂ}

omit [NeZero (d-1)] in
private theorem Isometry.one_sample (h : Isometry D F Q)
    (w : Window C d B e N) (x t : ℝ) (s : Sample (Mark d))
    (hs : Function.Injective (sampleMarks rapidity s)) :
    let A := under (classicalRate C d e (-x) t)
    let g := fun y => ‖1-sampleProduct (retained F A y) s‖^2
    Integrable g D.ν ∧ (∫ y, g y ∂D.ν) =
      2*classicalSample A (forward d) markHeight (label w.positive) Q s := by
  intro A g
  let L := positiveList A (forward d) s
  let M := negativeList A (forward d) s
  let r := sampleMarks (label w.positive) s
  let a := sampleMarks (fun z => z.1.1.1) s
  have hn : (L++M).Nodup := signedLists_nodup A (forward d) s
  have hw (i : Fin s.1) : (r i).r ≤ 1 :=
    (slab_bounds w.positive w.small (label_in_slab w.positive _)).2
  have he : g = distance F a r L M := by
    funext y
    exact retained_distance (C := C) (x := -x) (t := t) w.positive F s y
  have ha : classicalSample A (forward d) markHeight (label w.positive) Q s =
      planeCost (height ∘ a) Q L M r := by
    unfold classicalSample
    have hh : sampleMarks markHeight s = height ∘ a := by funext; rfl
    rw [hh]
  rw [ha,he]
  exact h s.1 a r L M hn hs hw

theorem retained_lists
    (hm : ∀ i, Measurable (fun z : Ω × (ℝ × ℝ) => F z.1 i z.2))
    (hu : ∀ y i z, ‖F y i z‖ = 1) (w : Window C d B e N) (x t : ℝ)
    (J : Sample (Mark d) → ℝ)
    (hi : let ρ := law d w.bounds.one e (-x) t
          Integrable J (sampleLaw ρ.mass ρ.normalize))
    (hj : let ρ := law d w.bounds.one e (-x) t
          let A := under (classicalRate C d e (-x) t)
          ∀ᵐ s ∂sampleLaw ρ.mass ρ.normalize,
            Integrable (fun y => ‖1-sampleProduct (retained F A y) s‖^2) D.ν ∧
              (∫ y, ‖1-sampleProduct (retained F A y) s‖^2 ∂D.ν) = 2 * J s) :
    let ρ := law d w.bounds.one e (-x) t
    Nonempty (Lists (Sample (Mark d)) D
      (damping (stripWeight C d 0) (stripWeight C d 1) F x e t)
      (fun y => x*coordinate (stripWeight C d 0) F e y)
      (fun y => t*coordinate (stripWeight C d 1) F e y)
      (∫ s, J s ∂sampleLaw ρ.mass ρ.normalize)) := by
  intro ρ
  let A := under (classicalRate C d e (-x) t)
  refine ⟨⟨sampleLaw ρ.mass ρ.normalize,inferInstance,
    (fun s y => sampleProduct (retained F A y) s),J,
    joint_sampleProduct (retained_measurable hm
      (under_measurable (w.classical_density (-x) t).measurable)),
    (fun s y => norm_sampleProduct (retained_unit hu A y) s),hi,rfl,hj,?_⟩⟩
  intro y
  have hF : Measurable (oriented (F y)) :=
    (oriented_measurable hm).comp measurable_prodMk_left
  refine (w.classical_generating (-x) t hF (oriented_unit hu y)).trans ?_
  have hi : Integrable (stripWeight C d 0 e) (volume.prod volume) := by
    simpa using (weights w).integrable (-1) 0
  have hj : Integrable (stripWeight C d 1 e) (volume.prod volume) := by
    simpa using (weights w).integrable 0 1
  exact signed_exponent (F := F y) hi hj (fun i => (hm i).comp measurable_prodMk_left) (hu y) x t

theorem Isometry.products (h : Isometry D F Q)
    (hm : ∀ i, Measurable (fun z : Ω × (ℝ × ℝ) => F z.1 i z.2))
    (hu : ∀ y i z, ‖F y i z‖ = 1) (w : Window C d B e N) (x t : ℝ) :
    Nonempty (Lists (Sample (Mark d)) D
      (damping (stripWeight C d 0) (stripWeight C d 1) F x e t)
      (fun y => x*coordinate (stripWeight C d 0) F e y)
      (fun y => t*coordinate (stripWeight C d 1) F e y)
      (Cell.profile Q C w.bounds.one e (-x) t)) := by
  rw [Cell.profile,dite_eq_left w.positive]
  refine retained_lists hm hu w x t _ (w.classical_integrable Q (-x) t) ?_
  filter_upwards [w.distinct_rapidities (-x) t] with s hs
  exact h.one_sample w x t s hs

end Static
end Kpz.Headline
