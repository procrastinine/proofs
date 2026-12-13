module

public import Mbl.Sun.Worst

/-!
# Autocorrelation simultaneously over volumes and times

The current Hamiltonian is a strongly measurable function of the past
draws. The running maximum includes the loss of spin autocorrelation at
every time in every volume through the present step.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun

open Matrix Complex MeasureTheory Mbl.Memory
open scoped Matrix.Norms.L2Operator

/-- A random Hamiltonian, the spin being followed, and a running maximum
of its losses of memory. -/
structure History (Ω ι : Type*) [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] where
  H : Ω → Matrix ι ι ℂ
  Z : Matrix ι ι ℂ
  peak : Ω → ℝ
  measurable : StronglyMeasurable H
  herm : ∀ x, (H x).IsHermitian
  sign : Z.IsHermitian
  square : Z * Z = 1
  measurable_peak : Measurable peak
  bounded : ∀ x, peak x ∈ Set.Icc (0 : ℝ) 2
  includes : ∀ x, worst (H x) Z ≤ peak x

namespace History

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace Ω]

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem extend_continuous :
    Continuous (extend : Matrix ι ι ℂ → Matrix (ι × Bool) (ι × Bool) ℂ) := by
  apply continuous_matrix
  intro i j
  exact (continuous_id'.matrix_elem i.1 j.1).mul continuous_const

variable {H : Matrix ι ι ℂ} {V : Matrix (ι × Bool) (ι × Bool) ℂ}

omit [Nonempty ι] in
lemma first_measurable (H : Matrix ι ι ℂ) (V : Matrix (ι × Bool) (ι × Bool) ℂ) :
    StronglyMeasurable (grow H V) :=
  (show Continuous (grow H V) by unfold grow; fun_prop).stronglyMeasurable

/-- Start at the instant the spin of interest is added to the bath. -/
def first (hH : H.IsHermitian) (hV : Reverses V) : History ℝ (ι × Bool) where
  H := grow H V
  Z := spin ι
  peak h := worst (grow H V h) (spin ι)
  measurable := first_measurable H V
  herm := grow_hermitian hH hV
  sign := spin_hermitian
  square := spin_square
  measurable_peak := worst_measurable (first_measurable H V)
    (grow_hermitian hH hV) spin_hermitian spin_square
  bounded h := worst_mem (grow_hermitian hH hV h) spin_hermitian spin_square
  includes _ := le_rfl

variable (F : History Ω ι) {W : Ω → Matrix (ι × Bool) (ι × Bool) ℂ}

omit [Nonempty ι] in
theorem grow_measurable (hm : StronglyMeasurable W) :
    StronglyMeasurable (fun x : Ω × ℝ => grow (F.H x.1) (W x.1) x.2) := by
  have hi : StronglyMeasurable (fun x : Ω × ℝ => (x.2 : ℂ)) :=
    Complex.continuous_ofReal.comp_stronglyMeasurable measurable_snd.stronglyMeasurable
  exact ((extend_continuous.comp_stronglyMeasurable
    (F.measurable.comp_measurable measurable_fst)).add
      (hm.comp_measurable measurable_fst)).add (hi.smul stronglyMeasurable_const)

/-- Add one spin and record the larger of the old and new maximal
deficits. The new coupling W can depend on the past. -/
def append (hm : StronglyMeasurable W) (hW : ∀ x, Reverses (W x)) :
    History (Ω × ℝ) (ι × Bool) where
  H x := grow (F.H x.1) (W x.1) x.2
  Z := extend F.Z
  peak x := max (F.peak x.1) (worst (grow (F.H x.1) (W x.1) x.2) (extend F.Z))
  measurable := F.grow_measurable hm
  herm x := grow_hermitian (F.herm x.1) (hW x.1) x.2
  sign := extend_hermitian F.sign
  square := by rw [← extend_mul, F.square, extend_one]
  measurable_peak := (F.measurable_peak.comp measurable_fst).sup
    (worst_measurable (F.grow_measurable hm)
      (fun x => grow_hermitian (F.herm x.1) (hW x.1) x.2)
      (extend_hermitian F.sign) (by rw [← extend_mul, F.square, extend_one]))
  bounded x := ⟨le_max_of_le_left (F.bounded x.1).1, max_le (F.bounded x.1).2
    (worst_mem (grow_hermitian (F.herm x.1) (hW x.1) x.2)
      (extend_hermitian F.sign) (by rw [← extend_mul, F.square, extend_one])).2⟩
  includes _ := le_max_right _ _

/-- Append a spin and begin tracking this new site. The Hamiltonian and
disorder are the same as for append, but the measured operator changes. -/
def restart (hm : StronglyMeasurable W) (hW : ∀ x, Reverses (W x)) :
    History (Ω × ℝ) (ι × Bool) where
  H := (F.append hm hW).H
  Z := spin ι
  peak x := worst ((F.append hm hW).H x) (spin ι)
  measurable := (F.append hm hW).measurable
  herm := (F.append hm hW).herm
  sign := spin_hermitian
  square := spin_square
  measurable_peak := worst_measurable (F.append hm hW).measurable
    (F.append hm hW).herm spin_hermitian spin_square
  bounded x := worst_mem ((F.append hm hW).herm x) spin_hermitian spin_square
  includes _ := le_rfl

theorem deficit_le_peak (x : Ω) (t : ℝ) : 1 - corr (F.H x) F.Z t ≤ F.peak x :=
  (deficit_le_worst (F.herm x) F.sign F.square t).trans (F.includes x)

omit [Nonempty ι] in
theorem peak_integrable (μ : Measure Ω) [IsFiniteMeasure μ] : Integrable F.peak μ :=
  (integrable_const (2 : ℝ)).mono' F.measurable_peak.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x =>
      (Real.norm_of_nonneg (F.bounded x).1).trans_le (F.bounded x).2)

omit [Nonempty ι] in
def allowed (w c : ℝ) (x : Ω) (a : ℝ) : Prop :=
  0 ≤ a ∧ Prepared (F.H x) F.Z w c a ∧ F.peak x ≤ 2 * (c * a)

variable {F} {μ : Measure Ω} {ν : Measure ℝ} {ρ c a r w v m k : ℝ}

omit [Nonempty ι] in
def Tracked (F : History Ω ι) (μ : Measure Ω) (w c m : ℝ) : Prop :=
  0 < c ∧ MeanBound μ (F.allowed w c) m

omit [Nonempty ι] in
theorem Tracked.bound (ht : F.Tracked μ w c m) [IsProbabilityMeasure μ] :
    (∫ x, F.peak x ∂μ) ≤ 2 * (c * m) := by
  rw [← mul_assoc]
  apply ht.2.scale (mul_pos (by norm_num) ht.1) (F.peak_integrable μ)
  intro x a ha
  rw [mul_assoc]
  exact ha.2.2

variable [IsProbabilityMeasure ν]

theorem first_tracked (hH : H.IsHermitian) (hV : Reverses V)
    (hν : BoundedDensity ν ρ) (hw : 0 < w) (hv : 0 < v) (hcost : price ρ w V ≤ k) :
    (first hH hV).Tracked ν w v (k / v) := by
  obtain ⟨g, hg, hi, he, hp⟩ := prepare_first hH hV hν hw hv
  refine ⟨hv, MeanBound.of_witness hi (he.trans (div_le_div_of_nonneg_right hcost hv.le))
    fun y => ⟨hg y, hp y, ?_⟩⟩
  exact (hp y).worst_le (grow_hermitian hH hV y) spin_hermitian spin_square

variable [IsProbabilityMeasure μ]

/-- Successive averaging. The price can be a function of the previous
draws. Its mean is enough for the bound. -/
theorem Tracked.append_average (ht : F.Tracked μ r c m)
    (hm : StronglyMeasurable W) (hW : ∀ x, Reverses (W x))
    (hν : BoundedDensity ν ρ) (hw : 0 < w) (hle : w ≤ r) (hv : 0 < v)
    {p : Ω → ℝ} (hi : Integrable p μ) (he : (∫ x, p x ∂μ) ≤ k)
    (hprice : ∀ x, price ρ w (W x) ≤ p x) :
    (F.append hm hW).Tracked (μ.prod ν) w (c + v) (m + k / v) := by
  refine ⟨add_pos ht.1 hv, ht.2.step (hi.div_const v) ?_ ?_⟩
  · rw [integral_div]
    exact div_le_div_of_nonneg_right he hv.le
  rintro x a ⟨ha,hp,hb⟩
  obtain ⟨g, hg, hj, hmean, hnew⟩ :=
    hp.grow ht.1 (F.herm x) (hW x) hν hw hle hv
  refine ⟨g, hj, hmean.trans (div_le_div_of_nonneg_right (hprice x) hv.le),
    fun y => ⟨add_nonneg ha (hg y), hnew y, ?_⟩⟩
  refine max_le (hb.trans ?_) ((hnew y).worst_le (grow_hermitian (F.herm x) (hW x) y)
    (extend_hermitian F.sign) (by rw [← extend_mul, F.square, extend_one]))
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (le_add_of_nonneg_right hv.le) (le_add_of_nonneg_right (hg y))
      ha (add_pos ht.1 hv).le) (by norm_num)

theorem restart_average (F : History Ω ι)
    (hm : StronglyMeasurable W) (hW : ∀ x, Reverses (W x))
    (hν : BoundedDensity ν ρ) (hw : 0 < w) (hv : 0 < v)
    (hi : Integrable (fun x => price ρ w (W x)) μ)
    (he : (∫ x, price ρ w (W x) ∂μ) ≤ k) :
    (F.restart hm hW).Tracked (μ.prod ν) w v (k / v) := by
  have hp : MeanBound μ (fun _ a => a = 0) 0 :=
    MeanBound.of_witness (integrable_const 0) (by simp) (fun _ => rfl)
  refine ⟨hv, ?_⟩
  rw [← zero_add (k/v)]
  refine hp.step (hi.div_const v) ?_ ?_
  · rw [integral_div]
    exact div_le_div_of_nonneg_right he hv.le
  rintro x a rfl
  obtain ⟨g,hg,hj,hb,hr⟩ := prepare_first (F.herm x) (hW x) hν hw hv
  refine ⟨g, hj, hb, fun y => ?_⟩
  rw [zero_add]
  exact ⟨hg y, hr y, (hr y).worst_le (grow_hermitian (F.herm x) (hW x) y)
    spin_hermitian spin_square⟩

theorem Tracked.append (ht : F.Tracked μ r c m)
    (hm : StronglyMeasurable W) (hW : ∀ x, Reverses (W x))
    (hν : BoundedDensity ν ρ) (hw : 0 < w) (hle : w ≤ r) (hv : 0 < v)
    (hprice : ∀ x, price ρ w (W x) ≤ k) :
    (F.append hm hW).Tracked (μ.prod ν) w (c + v) (m + k / v) := by
  exact ht.append_average hm hW hν hw hle hv (integrable_const k)
    (by simp) hprice

end History

end Mbl.Sun
