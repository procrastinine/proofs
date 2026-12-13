module

public import Mbl.Sun.Field
public import Mbl.Probability.Disorder

/-!
# Extending a spin value from the two uncoupled spectra

Take the lower envelope of cones from the two copies, capped at one.
The resulting function agrees with each proposed value whenever the
opposite copy is far enough away. The same estimate works at each step
for any nonincreasing sequence of positive resolutions.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun

open MeasureTheory Mbl.Probability

/-- An observable taking values in the unit interval around zero, with
variation controlled at resolution w. -/
structure Regular (w : ℝ) (f : ℝ → ℝ) : Prop where
  bound : ∀ x, |f x| ≤ 1
  lip : ∀ x y, |f x - f y| ≤ 2 / w * |x - y|

variable {w r : ℝ} {f : ℝ → ℝ}

theorem Regular.mono (hf : Regular w f) (hr : 0 < r) (hle : r ≤ w) :
    Regular r f where
  bound := hf.bound
  lip x y := (hf.lip x y).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hr hle)
      (abs_nonneg _))

theorem cost_nonneg (w x : ℝ) : 0 ≤ cost w x := by unfold cost; positivity

theorem Regular.cost_bound (hf : Regular w f) (hw : 0 < w) (x y : ℝ) :
    (f x - f y)^2 ≤ 8 * cost w (x - y) := by
  have hb : (f x - f y)^2 ≤ 2^2 := by
    apply sq_le_sq'
    · linarith [(abs_le.mp (hf.bound x)).1, (abs_le.mp (hf.bound y)).2]
    · linarith [(abs_le.mp (hf.bound x)).2, (abs_le.mp (hf.bound y)).1]
  have hl := hf.lip x y
  rw [div_mul_eq_mul_div, le_div_iff₀ hw] at hl
  have hsq := (sq_le_sq₀ (mul_nonneg (abs_nonneg _) hw.le)
    (by positivity)).mpr hl
  rw [mul_pow, mul_pow, sq_abs, sq_abs] at hsq
  rw [cost, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg (x - y))]

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- A capped Lipschitz extension that is also defined at collisions. -/
def envelope (w : ℝ) (x b : ι → ℝ) (y : ℝ) : ℝ :=
  min 1 (Finset.univ.inf' Finset.univ_nonempty
    (fun i => b i + 2 / w * |y - x i|))

variable {x b : ι → ℝ}

theorem envelope_le (w : ℝ) (x b : ι → ℝ) (y : ℝ) (i : ι) :
    envelope w x b y ≤ b i + 2 / w * |y - x i| :=
  (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))

private lemma envelope_move (hw : 0 < w) (x b : ι → ℝ) (y z : ℝ) :
    envelope w x b y - envelope w x b z ≤ 2 / w * |y - z| := by
  rw [sub_le_comm]
  unfold envelope
  apply le_min
  · exact (sub_le_self _ (by positivity)).trans (min_le_left _ _)
  · refine Finset.le_inf' _ _ fun i _ => ?_
    have hc := mul_le_mul_of_nonneg_left (abs_sub_le y z (x i))
      (by positivity : 0 ≤ 2 / w)
    have he := envelope_le w x b y i
    unfold envelope at he
    linarith

theorem envelope_regular (hw : 0 < w) (hb : ∀ i, |b i| ≤ 1) (x : ι → ℝ) :
    Regular w (envelope w x b) where
  bound y := by
    unfold envelope
    refine abs_le.mpr ⟨le_min (by norm_num) (Finset.le_inf' _ _ fun i _ => ?_),
      min_le_left _ _⟩
    exact (abs_le.mp (hb i)).1.trans (le_add_of_nonneg_right (by positivity))
  lip y z := by
    rw [abs_sub_le_iff]
    exact ⟨envelope_move hw x b y z, by rw [abs_sub_comm y z]; exact envelope_move hw x b z y⟩

/-- Only comparisons with the chosen source point i are needed. -/
theorem envelope_eq (hw : 0 < w) (hb : ∀ i, |b i| ≤ 1) (i : ι)
    (he : ∀ j, w ≤ |x i - x j| ∨ |b i - b j| ≤ 2 / w * |x i - x j|) :
    envelope w x b (x i) = b i := by
  refine le_antisymm (by simpa using envelope_le w x b (x i) i) ?_
  unfold envelope
  refine le_min (abs_le.mp (hb i)).2 (Finset.le_inf' _ _ fun j _ => ?_)
  rcases he j with h | h
  · have e := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 / w)
    rw [div_mul_cancel₀ _ hw.ne'] at e
    linarith [(abs_le.mp (hb i)).2, (abs_le.mp (hb j)).1]
  · linarith [(abs_le.mp h).2]


/-- The energy in the old basis at field h. -/
def bare (d σ : ι → ℝ) (h : ℝ) (i : ι) := d i + σ i * h

/-- For opposite slopes, an energy spacing at most w requires the field
to lie in this interval of length w. -/
def nearField (w d e s : ℝ) : Set ℝ :=
  Set.Icc (s * (e - d) / 2 - w / 2) (s * (e - d) / 2 + w / 2)

private theorem nearField_mem {s t d e h : ℝ} (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) (hne : s ≠ t) (hg : |(d + s * h) - (e + t * h)| < w) :
    h ∈ nearField w d e s := by
  rw [abs_lt] at hg
  rcases hs with hs|hs <;> rcases ht with ht|ht <;>
    subst s <;> subst t <;> first
    | exact (hne rfl).elim
    | exact ⟨by linarith, by linarith⟩

/-- We count also the intervals for identical slopes. This uniform
upper bound depends only on the old energies and slopes. -/
def collisions (w : ℝ) (d σ : ι → ℝ) (i : ι) (h : ℝ) : ℝ :=
  ∑ j, (nearField w (d i) (d j) (σ i)).indicator (1 : ℝ → ℝ) h

omit [Nonempty ι] in
theorem collisions_nonneg (w : ℝ) (d σ : ι → ℝ) (i : ι) (h : ℝ) :
    0 ≤ collisions w d σ i h :=
  Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => le_of_lt one_pos) h

omit [Nonempty ι] in
theorem collisions_average {μ : Measure ℝ} [IsFiniteMeasure μ] {ρ : ℝ}
    (hμ : BoundedDensity μ ρ) (hw : 0 < w) (d σ : ι → ℝ) (i : ι) :
    Integrable (collisions w d σ i) μ ∧
    (∫ h, collisions w d σ i h ∂μ) ≤ Fintype.card ι * (ρ * w) := by
  have hi (j : ι) : Integrable
      ((nearField w (d i) (d j) (σ i)).indicator (1 : ℝ → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Icc
  unfold collisions
  refine ⟨integrable_finsetSum _ (fun j _ => hi j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => hi j)]
  calc
    _ ≤ ∑ _j : ι, ρ * w := by
      refine Finset.sum_le_sum fun j _ => ?_
      unfold nearField
      rw [integral_indicator_one measurableSet_Icc, measureReal_def]
      refine (ENNReal.toReal_mono ?_ (hμ.2 _)).trans_eq ?_
      · rw [smul_apply, smul_eq_mul, Real.volume_Icc]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      · rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hμ.1,
          Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
        ring
    _ = _ := by simp

/-- The error against b i is controlled by a smooth transfer cost and
the number of collisions, without matching to a new label. -/
theorem envelope_cost_bound (hw : 0 < w) {d σ : ι → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hb : ∀ i, |b i| ≤ 1)
    (hl : ∀ i j, σ i = σ j → |b i - b j| ≤ 2 / w * |d i - d j|)
    (i : ι) (h y : ℝ) :
    (envelope w (bare d σ h) b y - b i)^2 ≤
      8 * cost w (y - bare d σ h i) + 4 * collisions w d σ i h := by
  have hf := envelope_regular hw hb (bare d σ h)
  by_cases hc : 1 ≤ collisions w d σ i h
  · have h₁ := abs_le.mp (hf.bound y)
    have h₂ := abs_le.mp (hb i)
    have hs : (envelope w (bare d σ h) b y - b i)^2 ≤ 2^2 := sq_le_sq'
      (by linarith) (by linarith)
    linarith [cost_nonneg w (y - bare d σ h i)]
  have he : envelope w (bare d σ h) b (bare d σ h i) = b i := by
    apply envelope_eq hw hb
    intro j
    by_cases he : σ i = σ j
    · right
      simpa only [bare, he, add_sub_add_right_eq_sub] using hl i j he
    · left
      by_contra! hclose
      have hm := nearField_mem (hσ i) (hσ j) he hclose
      apply hc
      unfold collisions
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun k => (nearField w (d i) (d k) (σ i)).indicator (1 : ℝ → ℝ) h)
        (fun k _ => Set.indicator_nonneg (fun _ _ => le_of_lt one_pos) h)
        (Finset.mem_univ j))
      rw [Set.indicator_of_mem hm]
      exact le_rfl
  have hcost := hf.cost_bound hw y (bare d σ h i)
  rw [he] at hcost
  exact hcost.trans (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (collisions_nonneg _ _ _ _ _)))

end Mbl.Sun
