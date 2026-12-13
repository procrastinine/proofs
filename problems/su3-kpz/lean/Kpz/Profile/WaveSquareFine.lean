import Kpz.Profile.WaveSquareRail
import Kpz.Profile.WaveSquareEnvelope

/-!
# The analytic curve of one edge

A mesh of size at most 1/(j+1) admits evaluation on the disk of radius
(j+1)/2. Radial extension from half that disk gives random continuous
functions whose restrictions to fixed disks have uniformly bounded moments.
-/

noncomputable section

open Matrix Filter Metric MeasureTheory Kpz.Profile.Scatter
open scoped Topology ENNReal Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Rail

open Square

variable {ι : Type} {n j : ℕ} {s : ι → RowLabel} {b R t : ℝ} {L : List ι}

structure Fine (j : ℕ) (s : ι → RowLabel) (b : ℝ) (L : List ι) : Prop where
  nodup : L.Nodup
  width : ∀ i ∈ L, (s i).r ≤ 1/((j:ℝ)+1)
  close : ∀ i ∈ L, |(s i).v-b| ≤ 1/((j:ℝ)+1)

def reach (j : ℕ) : ℝ := ((j:ℝ)+1)/4

lemma reach_pos (j : ℕ) : 0 < reach j := by unfold reach; positivity

lemma reach_large (R : ℝ) : ∀ᶠ j in atTop, R < reach j := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (4*R))]
    with j hj
  unfold reach
  linarith

namespace Fine

variable (h : Fine j s b L)

include h in
lemma short (i : ι) (hi : i ∈ L) : (s i).r ≤ 1 := by
  apply (h.width i hi).trans
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) j]

include h in
lemma disk (hr : R ≤ 2*reach j) : radius s b R L := by
  have ha : 1/((j:ℝ)+1) * (2*reach j) ≤ 1/2 := by
    unfold reach
    field_simp
    norm_num
  have hb (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/((j:ℝ)+1)) : x * R ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left hr hx).trans
      ((mul_le_mul_of_nonneg_right hx' (by have := reach_pos j; positivity)).trans ha)
  exact fun i hi => ⟨(s i).positive, hb _ (abs_nonneg _) (h.close i hi),
    hb _ (s i).positive.le (h.width i hi)⟩

include h in
lemma analytic (p : ι → Plane (Fin n)) (a c : Fin n) {z : ℂ} (hz : ‖z‖ ≤ 2*reach j) :
    DifferentiableAt ℂ (fun w => path s b L p w a c) z :=
  regular (h.disk le_rfl) p hz a c

def curve (h : Fine j s b L) (p : ι → Plane (Fin n)) (a c : Fin n) : Disk.Curve :=
  ⟨(fun z => path s b L p z a c) ∘ Disk.clip (reach j), by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hp := reach_pos j
    exact (h.analytic p a c ((Disk.clip_le hp z).trans
      ((min_le_left _ _).trans (by linarith)))).continuousAt.comp
        (Disk.clip_continuous hp).continuousAt⟩

lemma inside (p : ι → Plane (Fin n)) (a c : Fin n) {z : ℂ} (hz : ‖z‖ ≤ reach j) :
    h.curve p a c z = path s b L p z a c := by
  simp [curve,Disk.clip_id (reach_pos j) hz]

lemma measurable [Fintype ι] (a c : Fin n) :
    Measurable (fun p => h.curve p a c) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro z
  exact (continuous.matrix_elem a c).measurable

variable [Fintype ι] [NeZero n]

theorem even (n m : ℕ) [NeZero n] (R t : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [Fintype ι] {j : ℕ} {s : ι → RowLabel}
      {b : ℝ} {L : List ι} (h : Fine j s b L), duration n s L = t →
      ∀ z : ℂ, ‖z‖ ≤ R → ∀ a c : Fin n,
        (∫ p, ‖h.curve p a c z‖^(2*m) ∂ArrayLaw n ι) ≤ C := by
  obtain ⟨C,_,hC⟩ := entry_bound_le n m R
  refine ⟨Real.exp (C*t),by positivity,?_⟩
  intro ι _ j s b L h ht z hz a c
  rw [← ht]
  exact hC h.nodup h.short (h.disk
    ((Disk.clip_le (reach_pos j) z).trans ((min_le_left _ _).trans
      (by linarith [reach_pos j]))))
    ((Disk.clip_le (reach_pos j) z).trans ((min_le_right _ _).trans hz)) _ le_rfl a c

theorem control (n m : ℕ) [NeZero n] (t : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 0 < B → ∀ {ι : Type} [Fintype ι] {j : ℕ}
      {s : ι → RowLabel} {b : ℝ} {L : List ι} (h : Fine j s b L),
      duration n s L = t → ∀ a c : Fin n,
      ArrayLaw n ι {p | ¬Disk.Bound m (64*B) (h.curve p a c)} ≤ ENNReal.ofReal (C/B) := by
  obtain ⟨C,_,hC⟩ := entry_bound_le n 1 (2*((m:ℝ)+1))
  refine ⟨1+Real.exp (C*t),by positivity,?_⟩
  intro B hB ι _ j s b L h ht a c
  let R := min (2*reach j) (2*((m:ℝ)+1))
  have hr : 1/2 ≤ R := by
    unfold R reach
    exact le_min (by linarith [Nat.cast_nonneg (α := ℝ) j])
      (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hm : min (reach j) m ≤ R/2 := by
    unfold R
    rw [le_div_iff₀ (by norm_num)]
    exact le_min (by linarith [min_le_left (reach j) (m:ℝ)])
      (by linarith [min_le_right (reach j) (m:ℝ)])
  have hd := h.disk (show R ≤ 2*reach j from min_le_left _ _)
  have he (z : ℂ) : Continuous (fun p => path s b L p z a c) := continuous.matrix_elem a c
  refine Disk.envelope_tail (F := fun p z => path s b L p z a c) hr (reach_pos j) hm
    (fun p _ hz => regular hd p hz a c)
    (fun z _ => Coherent.integrable_cont (he z).norm)
    (fun z _ => (he z).measurable) ?_ hB
  intro z hz
  have hk := hC h.nodup h.short hd (min_le_right _ _) z hz a c
  rw [ht] at hk
  have hi := Coherent.integrable_cont (ν := ArrayLaw n ι) ((he z).norm.pow (2*1))
  refine (integral_mono (Coherent.integrable_cont (he z).norm)
    ((integrable_const (1:ℝ)).add hi) ?_).trans ?_
  · intro p
    simp only [Pi.add_apply]
    norm_num
    nlinarith [sq_nonneg (‖path s b L p z a c‖-1)]
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul]
    exact add_le_add_right hk _

end Fine

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Rail
