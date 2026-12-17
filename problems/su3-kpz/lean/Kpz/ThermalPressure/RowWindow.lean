import Kpz.ThermalPressure.RowProduct

/-!
# Second moments on a finite rapidity interval
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


namespace RowSum

variable {M : ℝ} {C : Cutoff} {i j : RowIndex d}

open scoped ComplexConjugate
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {a b c : Ω → ℂ} {L K : ℝ}

open PhaseEnergy Finset
variable {F : RowIndex d → Ω → ℂ → ℂ} {R D T B : ℝ}

def atReal (F : RowIndex d → Ω → ℂ → ℂ) (x : ℝ) (i : RowIndex d) (w : Ω) :=
  F i w x

/-- A common analytic and chord bound up to a finite width and rapidity.
Beyond this range unitarity and the strip energy control the real axis. -/
structure Window (μ : Measure Ω) (F : RowIndex d → Ω → ℂ → ℂ)
    (M R D T B : ℝ) : Prop where
  radius : 0 ≤ R
  cost : 0 ≤ D
  mass : 4 * μ.real Set.univ ≤ (D*R)^2
  slope : 2*PhaseEnergy.slope μ B ≤ D^2*R^3
  aperture : 1/2 ≤ T
  regular : ∀ i, RegularRow μ (F i)
  energy : ∀ i ∈ rowSupport d M, PhaseEnergy μ (F i) T B
  size : ∀ i ∈ rowSupport d M, ∀ x : ℝ, width i + |x| ≤ R →
    SquareBound μ (fun w => 1-F i w x) (D*width i*(width i+|x|))
  horizontal : ∀ i ∈ rowSupport d M, ∀ x : ℝ, width i + |x| ≤ R →
    SquareBound μ (fun w => F (nextRow i) w x-F i w x) (D*(width i+|x|))
  derivative : ∀ i ∈ rowSupport d M, ∀ x : ℝ, width i + |x| ≤ R →
    SquareBound μ (fun w => deriv (stripPhase (F i w)) x) (D*(width i+|x|)^2/width i)
  chord : ∀ i ∈ rowSupport d M, ∀ x : ℝ, width i + |x| ≤ R → ∀ t ∈ Set.Ioc 0 T,
    ∫ w, ‖PhaseEnergy.conjugatePair (F i w) t x - 1‖^2 ∂μ ≤ (D*(width i+|x|))^2

lemma unit_sub (ha : UnitPhase a) (hb : UnitPhase b)
    (hk : 0 ≤ K) (hK : 4 * μ.real Set.univ ≤ K^2) :
    SquareBound μ (fun w => a w - b w) K := by
  have hm := ha.measurable.sub hb.measurable
  have h : ∀ w, ‖a w-b w‖^2 ≤ 4 := by
    intro w
    have h := norm_sub_le (a w) (b w)
    rw [ha.norm,hb.norm] at h
    nlinarith [norm_nonneg (a w-b w)]
  refine ⟨hk,hm,(integrable_const (4:ℝ)).mono' (hm.norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => by simpa using h w),?_⟩
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => sq_nonneg _)
    (integrable_const (4:ℝ)) (Filter.Eventually.of_forall h)).trans ?_
  simpa [smul_eq_mul,mul_comm] using hK

omit [IsFiniteMeasure μ] in
lemma square_reverse (h : SquareBound μ (fun w => a w - b w) K) :
    SquareBound μ (fun w => b w - a w) K := by
  have hh : (fun w => b w - a w) = fun w => -(a w-b w) := by funext; ring
  rw [hh]
  exact ⟨h.nonneg,h.measurable.neg,by simpa only [norm_neg] using h.integrable,by simpa only [norm_neg] using h.budget⟩

namespace Window

variable (h : Window μ F M R D T B)
include h

omit [IsFiniteMeasure μ] in
lemma unit (i : RowIndex d) (x : ℝ) : UnitPhase (atReal F x i) :=
  ⟨(h.regular i).measurable.comp (measurable_id.prodMk measurable_const),
    fun w => real_unit ((h.regular i).path w) x⟩

omit [IsFiniteMeasure μ] in
lemma far (x : ℝ) (hl : R ≤ width i + |x|) :
    4 * μ.real Set.univ ≤ (D*(width i+|x|))^2 :=
  h.mass.trans (pow_le_pow_left₀ (mul_nonneg h.cost h.radius)
    (mul_le_mul_of_nonneg_left hl h.cost) _)

lemma amplitude (hi : i ∈ rowSupport d M) (x : ℝ) :
    SquareBound μ (fun w => 1-atReal F x i w) (D*width i*(width i+|x|)) := by
  rcases le_total (width i + |x|) R with hl | hl
  · exact h.size i hi x hl
  have hp := width_pos i
  have hd := h.cost
  exact (unit_sub UnitPhase.one (h.unit i x) (by positivity) (h.far x hl)).mono
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hd (width_one i)) (by positivity))

lemma step (hi : i ∈ rowSupport d M) (x : ℝ) :
    SquareBound μ (fun w => atReal F x (nextRow i) w-atReal F x i w) (D*(width i+|x|)) := by
  rcases le_total (width i + |x|) R with hl | hl
  · exact h.horizontal i hi x hl
  have hp := width_pos i
  have hd := h.cost
  exact unit_sub (h.unit _ x) (h.unit _ x) (by positivity) (h.far x hl)

lemma adjacent (hi : i ∈ rowSupport d M) (x : ℝ) (hj : j ∈ H i) :
    SquareBound μ (fun w => atReal F x j w-atReal F x i w) (D*(width i+|x|)) := by
  rcases horizontal_iff.mp hj with rfl|rfl
  · exact h.step hi x
  have hm : j ∈ rowSupport d M := by
    simp [rowSupport,nextRow] at hi ⊢
    omega
  exact (square_reverse (h.step hm x)).mono
    (mul_le_mul_of_nonneg_left (by rw [width_next]; linarith) h.cost)

lemma edge (hi : i ∈ rowSupport d M) (x : ℝ) (hc : (H i).card < 2) :
    SquareBound μ (fun w => 1-atReal F x i w) (D*(width i+|x|)) := by
  have hw : width i = 1 := by
    rcases i with ⟨a,k⟩
    cases k
    · simp [width]
    · rename_i k
      have ht : (a,k+1+1) ∉ ({(a,k)} : Finset (RowIndex d)) := by simp [RowIndex];omega
      simp [H,Finset.card_insert_of_notMem ht] at hc
  simpa only [hw,mul_one] using h.amplitude hi x

lemma lift_gap (hi : i ∈ rowSupport d M) (Z : Jet.Test Ω) (x : ℝ) :
    |axisError μ Z (F i) x - axisError μ Z (F i) 0| ≤ D^2*(width i+|x|)^4 :=
  (h.regular i).increment Z (h.energy i hi) (by linarith [h.aperture])
    (width_one i) h.radius h.slope (h.size i hi) (h.derivative i hi) x


lemma chord_all (hi : i ∈ rowSupport d M) (x t : ℝ) (ht : t ∈ Set.Ioc 0 T) :
    ∫ w, ‖conjugatePair (F i w) t x - 1‖^2 ∂μ ≤ (D*(width i+|x|))^2 := by
  rcases le_total (width i + |x|) R with hl | hl
  · exact h.chord i hi x hl t ht
  have hh : |t| < 1 := (abs_of_pos ht.1).trans_lt (ht.2.trans_lt (h.energy i hi).closed)
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => sq_nonneg _)
    (integrable_const (4:ℝ)) (Filter.Eventually.of_forall fun w => ?_)).trans ?_
  · have hq := norm_sub_le (conjugatePair (F i w) t x) 1
    rw [paired_unit ((h.regular i).path w) x hh,norm_one] at hq
    nlinarith [norm_nonneg (conjugatePair (F i w) t x - 1)]
  simpa [smul_eq_mul,mul_comm] using h.far x hl

lemma cross (hi : i ∈ rowSupport d M) (Z : Jet.Test Ω) (x : ℝ) :
    |wedge μ Z (atReal F x i) (atReal F x (nextRow i))| ≤
      D^2*width i*(width i+|x|)^2 :=
  ((h.unit i x).wedge_bound (h.unit (nextRow i) x) Z
    (h.amplitude hi x) (h.step hi x)).trans_eq (by ring)

lemma forward (hi : i ∈ rowSupport d M) (Z : Jet.Test Ω) (x : ℝ) :
    |coupled μ Z (atReal F x i) (atReal F x) (H i) -
      ((∑ j ∈ H i, entry μ Z (atReal F x j))-2*entry μ Z (atReal F x i)+
        (∑ j ∈ H i, wedge μ Z (atReal F x i) (atReal F x j)))| ≤ (D*(width i+|x|))^2 :=
  paired_approx (h.unit i x) Z (horizontal_card i)
    (fun j _ => h.unit j x) (fun _ hj => h.adjacent hi x hj) (h.edge hi x)

lemma transverse (hi : i ∈ rowSupport d M) (Z : Jet.Test Ω) (x : ℝ) :
    |coupled μ Z (atReal F x i) (atReal F x) (V i) -
      ((∑ j ∈ V i, entry μ Z (atReal F x j))-2*entry μ Z (atReal F x i))| ≤
      8*(D*width i*(width i+|x|))^2 := by
  have ha := h.amplitude hi x
  refine (unpaired_approx (K := 2*(D*width i*(width i+|x|))) (h.unit i x) Z
    (vertical_card i) (fun j _ => h.unit j x) ha ?_ (fun _ => ha.mono (by linarith [ha.nonneg]))
    ).trans_eq (by ring)
  intro j hj
  have hm := (vertical_iff.mp hj).1
  have hj' : j ∈ rowSupport d M := by simpa [rowSupport,hm] using hi
  have hw : width j = width i := by simp [width,hm]
  have he := h.amplitude hj' x
  rw [hw] at he
  have hf := (square_reverse (a := (1 : Ω → ℂ)) he).add ha
  simpa only [Pi.one_apply,sub_add_sub_cancel,two_mul] using hf

end Window

end RowSum

end Kpz.ThermalPressure
