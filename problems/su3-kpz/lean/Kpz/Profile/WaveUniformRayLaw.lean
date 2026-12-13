import Kpz.Profile.WaveUniformMovement
import Kpz.Profile.WaveUniformLogIncrement

/-!
# A one-step logarithmic increment

The scalar increment at a fixed rank is computed from two projected
masses of the incoming line. Its distribution does not depend on the
choice of the input frame, including when this frame is chosen using
all the previous sites.
-/

noncomputable section

open Matrix Real MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator ComplexConjugate ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {n k : ℕ} {U P T : SquareMatrix n} {L : Line n}

lemma scalar_left (P : SquareMatrix n) : Continuous (fun L : Line n => scalar P L.val) :=
  Complex.continuous_re.comp (continuous_const.matrix_mul continuous_subtype_val).matrix_trace

lemma scalar_range (hp : IsStarProjection P) (hl : IsLine L) :
    scalar P L.val ∈ Set.Icc (0:ℝ) 1 := by
  have he := bounded_overlap L.property hp
  rwa [scalar_comm,line_trace hl,Complex.one_re] at he

lemma screen_trace (hu : Uᴴ*U=1) (hk : k ≤ n) : trace (screen U hk) = k := by
  rw [screen,trace_mul_comm,columns_iso hu,trace_one,Fintype.card_fin]

def mark (T : SquareMatrix n) (L : Line n) := scalar T L.val - 1/(n:ℝ)

lemma mark_continuous (T : SquareMatrix n) : Continuous (mark T) :=
  (scalar_left T).sub continuous_const

def increment (x : ℝ) (U : SquareMatrix n) (j : Fin n) (L : Line n) :=
  logStretch x (scalar (screen U j.isLt) L.val) -
  logStretch x (scalar (screen U j.isLt.le) L.val) - x/n

lemma increment_measurable (x : ℝ) (U : SquareMatrix n) (j : Fin n) :
    Measurable (increment x U j) := by
  unfold increment logStretch scalar
  fun_prop

lemma increment_linear (hu : Uᴴ*U=1) (hl : IsLine L) (x : ℝ) (j : Fin n) :
    |increment x U j L - x*mark (slit U j) L| ≤ 2*x^2 := by
  have h₁ := stretch_linear (scalar_range (screen_star hu j.isLt) hl) x
  have h₂ := stretch_linear (scalar_range (screen_star hu j.isLt.le) hl) x
  have he : scalar (screen U j.isLt) L.val =
      scalar (screen U j.isLt.le) L.val + scalar (slit U j) L.val := by
    rw [screen_step,scalar_comm,scalar_add,scalar_comm,scalar_comm L.val]
  have ha := abs_sub _ _ |>.trans (add_le_add h₁ h₂)
  unfold increment mark
  rw [show x/(n:ℝ) = x*(1/n) by ring]
  refine le_trans (le_of_eq ?_) (ha.trans_eq (by ring))
  congr 1
  linear_combination x * he

lemma mark_bound (ht : IsStarProjection T) (hl : IsLine L) : |mark T L| ≤ 1 := by
  have hn : 1 ≤ (n:ℝ) := by
    obtain ⟨v,hv,_⟩ := hl
    cases Nat.eq_zero_or_pos n with
    | inl hz =>
      subst n
      have : v = 0 := Subsingleton.elim _ _
      simp [this] at hv
    | inr hz => exact_mod_cast hz
  have hh := scalar_range ht hl
  rw [mark,abs_le]
  constructor <;> linarith only [hh.1,hh.2,one_div_le_one_div_of_le zero_lt_one hn,
    show 0 ≤ 1/(n:ℝ) by positivity]

lemma increment_bound (hu : Uᴴ*U=1) (hl : IsLine L) (x : ℝ) (j : Fin n) :
    |increment x U j L| ≤ 2*x^2 + |x| := by
  refine (le_abs_self _).trans ?_
  rw [abs_abs]
  have hv := increment_linear hu hl x j
  have hw : |x*mark (slit U j) L| ≤ |x| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (mark_bound (slit_star hu j) hl)
  linarith only [hw,hv,abs_sub_abs_le_abs_sub (increment x U j L) (x*mark (slit U j) L)]

lemma rotated_screen (hu : Uᴴ*U=1) (hk : k ≤ n) (L : SquareMatrix n) :
    scalar (screen U hk) (U*L*Uᴴ) = scalar (screen 1 hk) L := by
  rw [scalar,scalar,screen,screen,columns_eq,columns_eq,Matrix.one_mul,conjTranspose_mul]
  have h₁ (X : SquareMatrix n) : Uᴴ * (U*X) = X := by rw [← Matrix.mul_assoc,hu,Matrix.one_mul]
  simp only [Matrix.mul_assoc,h₁]
  simp only [← Matrix.mul_assoc]
  rw [trace_mul_cycle]
  simp only [← Matrix.mul_assoc,hu,Matrix.one_mul]

variable [NeZero n]

lemma increment_rotate (u : unitaryGroup (Fin n) ℂ) (x : ℝ) (j : Fin n) (L : Line n) :
    increment x u.val j (rotatePlane u L) = increment x 1 j L := by
  unfold increment
  rw [show (rotatePlane u L).val = u.val*L.val*u.valᴴ by rfl]
  rw [rotated_screen (UnitaryGroup.star_mul_self u),rotated_screen (UnitaryGroup.star_mul_self u)]


lemma increment_mem (hu : Uᴴ*U=1) (x : ℝ) (j : Fin n) :
    MemLp (increment x U j) 2 (lineLaw n) :=
  MemLp.of_bound (increment_measurable x U j).aestronglyMeasurable (2*x^2+|x|)
    (lineLaw_line.mono fun L hl => by rw [Real.norm_eq_abs]; exact increment_bound hu hl x j)

def siteMean (x : ℝ) (j : Fin n) := ∫ L, increment x 1 j L ∂lineLaw n

def freshLog (x : ℝ) (U : SquareMatrix n) (j : Fin n) (L : Line n) :=
  increment x U j L - siteMean x j

def siteVariance (x : ℝ) (j : Fin n) := ∫ L, freshLog x 1 j L^2 ∂lineLaw n

lemma increment_mean (hu : Uᴴ*U=1) (x : ℝ) (j : Fin n) :
    (∫ L, increment x U j L ∂lineLaw n) = siteMean x j := by
  let u : unitaryGroup (Fin n) ℂ := ⟨U,mem_unitaryGroup_iff.mpr (mul_eq_one_comm.mp hu)⟩
  have hm : MeasurePreserving (rotatePlane u) (lineLaw n) (lineLaw n) := orbitLaw_invariant (basePlane n) u
  have he := integral_map (μ := lineLaw n) hm.measurable.aemeasurable
    (increment_measurable x U j).aestronglyMeasurable
  rw [hm.map_eq] at he
  exact he.trans (integral_congr_ae (.of_forall (fun L => increment_rotate u x j L)))

lemma freshLog_mem (hu : Uᴴ*U=1) (x : ℝ) (j : Fin n) :
    MemLp (freshLog x U j) 2 (lineLaw n) :=
  (increment_mem hu x j).sub (memLp_const _)

lemma freshLog_mean (hu : Uᴴ*U=1) (x : ℝ) (j : Fin n) :
    (∫ L, freshLog x U j L ∂lineLaw n) = 0 := by
  rw [freshLog_def,integral_sub ((increment_mem hu x j).integrable (by norm_num))
    (integrable_const _),increment_mean hu]
  simp
where
  freshLog_def : freshLog x U j = fun L => increment x U j L - siteMean x j := rfl

lemma freshLog_variance (hu : Uᴴ*U=1) (x : ℝ) (j : Fin n) :
    (∫ L, freshLog x U j L^2 ∂lineLaw n) = siteVariance x j := by
  let u : unitaryGroup (Fin n) ℂ := ⟨U,mem_unitaryGroup_iff.mpr (mul_eq_one_comm.mp hu)⟩
  have hm : MeasurePreserving (rotatePlane u) (lineLaw n) (lineLaw n) := orbitLaw_invariant (basePlane n) u
  have he := integral_map (μ := lineLaw n) hm.measurable.aemeasurable
    ((((increment_measurable x U j).sub_const (siteMean x j)).pow_const 2).aestronglyMeasurable)
  rw [hm.map_eq] at he
  refine he.trans (integral_congr_ae (.of_forall fun L => ?_))
  change (increment x u.val j (rotatePlane u L)-_)^2 = _
  rw [increment_rotate]
  rfl

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
