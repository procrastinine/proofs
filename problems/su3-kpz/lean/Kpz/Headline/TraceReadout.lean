import Kpz.Headline.TraceLawWords
import Kpz.Profile.WaveUniformOrigin

/-!
# Recovering an initial real coordinate from a countable list

At length t tending to zero through powers of one half, an error of at
most t cubed in the squared chord integral is summable after division by
t squared. Thus the imaginary parts divided by t recover the real
momentum almost surely, without a choice of branch for the logarithm.
-/

noncomputable section

open Set Real Filter MeasureTheory
open scoped Topology ComplexConjugate ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Kpz.Headline.Static.Torus Kpz.Profile.Scatter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → ℝ × ℝ → ℂ}
  {n : ℕ} [NeZero n] {Q : SquareMatrix n} {c b : ℝ} {ι : Type}

namespace Spatial

def length (j : ℕ) := (1/2:ℝ)^j

lemma length_pos (j : ℕ) : 0 < length j := by unfold length; positivity

lemma length_sum : Summable length :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma sine_limit (p : ℝ) :
    Tendsto (fun j => (phase (length j*p)).im / length j) atTop (𝓝 p) := by
  have ht := length_sum.tendsto_atTop_zero.mul_const p
  rw [zero_mul] at ht
  have hs := ((continuous_sinc.tendsto _).comp ht).const_mul p
  rw [Real.sinc_zero,mul_one] at hs
  refine hs.congr' (.of_forall fun j => ?_)
  simp only [Function.comp_apply,phase,mul_comm Complex.I,Complex.exp_ofReal_mul_I_im]
  have hj := length_pos j
  by_cases hp : p = 0
  · simp [hp]
  rw [Real.sinc_of_ne_zero (mul_ne_zero hj.ne' hp)]
  field_simp

private lemma vanishing {f : ℕ → Ω → ℝ} (hm : ∀ j, Measurable (f j))
    (hp : ∀ j y, 0 ≤ f j y) (hi : ∀ j, Integrable (f j) μ)
    (hb : ∀ j, (∫ y, f j y ∂μ) ≤ length j) :
    ∀ᵐ y ∂μ, Tendsto (fun j => f j y) atTop (𝓝 0) := by
  let g (j : ℕ) (y : Ω) := ENNReal.ofReal (f j y)
  have hg (j : ℕ) : Measurable (g j) := (hm j).ennreal_ofReal
  have h (j : ℕ) : (∫⁻ y, g j y ∂μ) ≤ ENNReal.ofReal (length j) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi j) (.of_forall (hp j))]
    exact ENNReal.ofReal_le_ofReal (hb j)
  have ht : (∫⁻ y, ∑' j, g j y ∂μ) ≠ ∞ := by
    rw [lintegral_tsum fun j => (hg j).aemeasurable]
    apply ne_of_lt
    refine (tsum_le_tsum h).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => (length_pos j).le) length_sum]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum hg) ht] with y hy
  have hl := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hy.ne)
  simpa only [Function.comp_def,g,ENNReal.toReal_ofReal (hp _ _),ENNReal.toReal_zero] using hl

/-- Approximation on a sequence of small spatial intervals. -/
theorem inversion {p : Ω → ℝ} {u : ℕ → Ω → ℂ}
    (hm : Measurable p) (hu : ∀ j, Measurable (u j))
    (ha : ∀ j, Integrable (fun y => ‖u j y-phase (length j*p y)‖^2) μ ∧
      (∫ y, ‖u j y-phase (length j*p y)‖^2 ∂μ) ≤ length j^3) :
    ∀ᵐ y ∂μ, Tendsto (fun j => (u j y).im / length j) atTop (𝓝 (p y)) := by
  let E (j : ℕ) (y : Ω) := ‖u j y-phase (length j*p y)‖^2 / length j^2
  have hE (j : ℕ) : Measurable (E j) := by
    have hp : Measurable (fun y => phase (length j*p y)) := by unfold phase; fun_prop
    exact ((hu j).sub hp).norm.pow_const 2 |>.div_const _
  have hI (j : ℕ) : Integrable (E j) μ := (ha j).1.div_const _
  have hB (j : ℕ) : (∫ y, E j y ∂μ) ≤ length j := by
    unfold E
    rw [integral_div]
    exact (div_le_iff₀ (sq_pos_of_pos (length_pos j))).mpr ((ha j).2.trans_eq (by ring))
  filter_upwards [vanishing hE (fun j y => by unfold E; positivity) hI hB] with y hy
  have ht := hy.sqrt
  rw [sqrt_zero] at ht
  have hδ : Tendsto (fun j => (u j y).im/length j -
      (phase (length j*p y)).im/length j) atTop (𝓝 0) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun j => ?_) ht)
    unfold E
    rw [Real.dist_eq,sub_zero,← sub_div,abs_div,abs_of_pos (length_pos j),
      Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (length_pos j).le]
    exact div_le_div_of_nonneg_right (Complex.abs_im_le_norm (u j y-phase (length j*p y))) (length_pos j).le
  simpa only [sub_add_cancel,zero_add] using hδ.add (sine_limit (p y))

/-- Widths and multiplicities used to recover a real momentum. -/
structure Sequence where
  size : ℕ → ℕ
  radius : ∀ j, Fin (size j) → ℝ
  count : ∀ j, Fin (size j) → ℕ
  pos : ∀ j i, 0 < radius j i

namespace Sequence

variable (A : Sequence)

abbrev Index := Σ j, Fin (A.size j)

def width (i : A.Index) := A.radius i.1 i.2

def labels (b : ℝ) (i : A.Index) : RowLabel := ⟨b,A.width i,A.pos _ _⟩

def scale (hc : 0 < c) : Sequence where
  size := A.size
  radius := fun j i => c*A.radius j i
  count := A.count
  pos := fun j i => mul_pos hc (A.pos j i)

def estimate (j : ℕ) (z : A.Index → ℂ) :=
  (∏ i : Fin (A.size j), z ⟨j,i⟩ ^ A.count j i).im / length j

/-- The odd extension agrees with the ordinary limit wherever the latter
exists. This allows simultaneous conjugation on the whole measurable space. -/
def limit (z : A.Index → ℂ) :=
  (limsup (fun j => A.estimate j z) atTop - limsup (fun j => -A.estimate j z) atTop)/2

lemma measurable_limit : Measurable A.limit := by
  have hm (j : ℕ) : Measurable (A.estimate j) := by
    have hg : Measurable (fun z : A.Index → ℂ =>
        ∏ i : Fin (A.size j), z ⟨j,i⟩ ^ A.count j i) :=
      Finset.measurable_prod _ fun i _ => (measurable_pi_apply _).pow_const _
    exact (Complex.continuous_im.measurable.comp hg).div_const _
  exact ((Measurable.limsup hm).sub (Measurable.limsup (fun j => (hm j).neg))).div_const _

lemma limit_conj (z : A.Index → ℂ) : A.limit (fun i => conj (z i)) = -A.limit z := by
  have he (j) : A.estimate j (fun i => conj (z i)) = -A.estimate j z := by
    simp only [estimate,← map_pow,← map_prod,Complex.conj_im,neg_div]
  simp only [limit,he,neg_neg]
  ring

def read (F : Ω → ℝ × ℝ → ℂ) (b : ℝ) (y : Ω) := A.limit (signs F (A.labels b) y)

lemma read_measurable (hm : ∀ z, Measurable (fun y => F y z)) (b : ℝ) :
    Measurable (A.read F b) :=
  A.measurable_limit.comp (signs_measurable hm _)

omit [MeasurableSpace Ω] in
lemma read_zero (b : ℝ) (y : Ω) (he : ∀ i, F y (A.width i,b) = 1) :
    A.read F b y = 0 := by
  have h : signs F (A.labels b) y = fun _ => (1:ℂ) := funext he
  rw [read,h]
  unfold limit
  simp [estimate]

lemma read_of_error {p : Ω → ℝ} (hp : Measurable p)
    (hf : ∀ z, Measurable (fun y => F y z))
    (he : ∀ j, let e := fun y =>
      ‖(∏ i, F y (A.radius j i,0)^A.count j i)-phase (length j*p y)‖^2
      Integrable e μ ∧ (∫ y, e y ∂μ) ≤ length j^3) :
    A.read F 0 =ᵐ[μ] p := by
  have h := inversion hp
    (u := fun j y => ∏ i, F y (A.radius j i,0)^A.count j i)
    (fun j => Finset.measurable_prod _ fun i _ => (hf _).pow_const _) he
  filter_upwards [h] with y hy
  have ht : Tendsto (fun j => A.estimate j (signs F (A.labels 0) y)) atTop (𝓝 (p y)) := hy
  rw [read,limit,ht.limsup_eq,ht.neg.limsup_eq]
  ring

omit [MeasurableSpace Ω] in
lemma reads (b : ℝ) (y : Ω) (hc : 0 < c) :
    A.limit (signs (moved c b F) (A.labels 0) y) = (A.scale hc).read F b y := by
  simp only [read,limit,estimate,labels,signs,moved,width,scale,mul_zero,zero_add]
  rfl

end Sequence

end Spatial

open Spatial

variable {D : Cut Ω}

omit [NeZero n] in
theorem Origin.sequence (h : Origin D F n) (hr : Regular D.ν F)
    (hp : Measurable (D.p 0)) {R : ℝ} (hR : 0 < R) :
    ∃ A : Spatial.Sequence, (∀ i, A.width i ≤ R) ∧ A.read F 0 =ᵐ[D.ν] D.p 0 := by
  have ha (j : ℕ) := h (Spatial.length j) (min R (Spatial.length j^3)) (length_pos j)
    (lt_min hR (pow_pos (length_pos j) _))
  choose m r k hk using ha
  let A : Spatial.Sequence := ⟨m,r,k,fun j i => ((hk j).1 i).1⟩
  refine ⟨A,fun i => (((hk i.1).1 i.2).2.trans (min_le_left _ _)),
    A.read_of_error hp hr.measurable (fun j => ?_)⟩
  exact ⟨(hk j).2.2.1,(hk j).2.2.2.trans (min_le_right _ _)⟩

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
