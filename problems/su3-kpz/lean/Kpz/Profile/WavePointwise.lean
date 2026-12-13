import Kpz.Profile.WaveWindow

/-!
# Simultaneous bounds for the real and imaginary parts of a row

An identity at fixed rapidity has a momentum exceptional set that can
depend on rapidity. A measurable family permits interchanging the two
quantifiers. On the support of the cutoff, the resulting bounds depend
only on the width scale and the absolute value of the rapidity.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


def windowConstant (d : ℕ) : ℝ := 3*(d:ℝ)*(3+d)

lemma windowConstant_pos (d : ℕ) [NeZero d] : 0 < windowConstant d := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  unfold windowConstant
  positivity

def rowScale (d : ℕ) (M k : ℝ) := windowConstant d * M * Dk k

def rawLoss (k : ℝ) (z : RowIndex d × ℝ) :=
  (d:ℝ)/2 * ((z.1.2+1:ℕ):ℝ)^2 *
    (z.2^2+halfWidth (z.1.1.val+1) (z.1.2+1)^2) * Dk k^2

omit [NeZero d] in
lemma rawLoss_measurable (d : ℕ) :
    Measurable (fun z : ℝ × (RowIndex d × ℝ) => rawLoss z.1 z.2) := by
  have h : Measurable (fun z : ℝ × (RowIndex d × ℝ) => z.2.1.1.val) := by fun_prop
  unfold rawLoss halfWidth Dk
  fun_prop

lemma rawLoss_bound {M : ℝ} (hm : 1 ≤ M) (k : ℝ) (z : RowIndex d × ℝ)
    (hs : (z.1.2:ℝ)+1 ≤ 3*M) :
    2 * rawLoss k z ≤ rowScale d M k ^ 2 * (M+|z.2|)^2 := by
  have hd : (1:ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have ha : ((z.1.1.val+1:ℕ):ℝ) ≤ d := by exact_mod_cast row_height z.1
  have hw : halfWidth (z.1.1.val+1) (z.1.2+1) ≤ (3+(d:ℝ))*M := by
    unfold halfWidth
    push_cast at ha ⊢
    nlinarith
  have hw' : 0 ≤ halfWidth (z.1.1.val+1) (z.1.2+1) := by unfold halfWidth; positivity
  have hu : z.2^2 + halfWidth (z.1.1.val+1) (z.1.2+1)^2 ≤
      ((3+(d:ℝ))*(M+|z.2|))^2 := by
    rw [← sq_abs z.2]
    apply le_trans (b := (|z.2|+halfWidth (z.1.1.val+1) (z.1.2+1))^2)
    · nlinarith [mul_nonneg (abs_nonneg z.2) hw']
    gcongr
    nlinarith [abs_nonneg z.2]
  have hd' : (d:ℝ) ≤ (d:ℝ)^2 := by nlinarith
  unfold rawLoss rowScale windowConstant
  rw [Nat.cast_succ]
  calc
    _ ≤ 2 * ((d:ℝ)^2/2 * (3*M)^2 * ((3+(d:ℝ))*(M+|z.2|))^2 * Dk k^2) := by
        gcongr
    _ = _ := by ring

namespace JointRows

variable (J : JointRows hS q Q κ)

def loss (p : ℝ × Ω) (z : RowIndex d × ℝ) : ℝ := 1 - (J.F p z.1 z.2).re

def phase (p : ℝ × Ω) (z : RowIndex d × ℝ) : ℝ := (J.F p z.1 z.2).im

lemma measurable_loss : Measurable (Function.uncurry J.loss) :=
  measurable_const.sub J.measurable.re

lemma measurable_phase : Measurable (Function.uncurry J.phase) := J.measurable.im

lemma loss_nonneg (p : ℝ × Ω) (z : RowIndex d × ℝ) : 0 ≤ J.loss p z :=
  sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (J.unit p _ _))

lemma loss_bound (p : ℝ × Ω) (z : RowIndex d × ℝ) : |J.loss p z| ≤ 2 := by
  have h := (Complex.abs_re_le_norm _).trans_eq (J.unit p z.1 z.2)
  rw [abs_of_nonneg (J.loss_nonneg p z)]
  unfold loss
  linarith [abs_le.mp h]

lemma phase_bound (p : ℝ × Ω) (z : RowIndex d × ℝ) : |J.phase p z| ≤ 1 :=
  (Complex.abs_im_le_norm _).trans_eq (J.unit p _ _)

lemma phase_sq_le (p : ℝ × Ω) (z : RowIndex d × ℝ) : J.phase p z^2 ≤ 2*J.loss p z := by
  let w := J.F p z.1 z.2
  have hw : ‖w‖ = 1 := J.unit p _ _
  have he := Complex.normSq_eq_norm_sq w
  rw [hw,one_pow,Complex.normSq_apply] at he
  change w.im^2 ≤ 2*(1-w.re)
  nlinarith [sq_nonneg (1-w.re)]

lemma measurable_loss_at (k : ℝ) :
    Measurable (Function.uncurry (fun z => J.loss (k,z))) :=
  J.measurable_loss.comp (((measurable_const (a := k)).prodMk measurable_fst).prodMk measurable_snd)

lemma measurable_phase_at (k : ℝ) :
    Measurable (Function.uncurry (fun z => J.phase (k,z))) :=
  J.measurable_phase.comp (((measurable_const (a := k)).prodMk measurable_fst).prodMk measurable_snd)

variable [IsMarkovKernel κ]

theorem simultaneous (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0)
    (ν : Measure (RowIndex d × ℝ)) [SFinite ν] :
    ∀ᵐ k ∂brillouin, ∀ᵐ r ∂ν,
      (∫ z, J.loss (k,z) r ∂κ k) ≤ rawLoss k r ∧
      (∫ z, J.phase (k,z) r^2 ∂κ k) ≤ 2*rawLoss k r := by
  have hm : Measurable (fun p : ℝ × (RowIndex d × ℝ) =>
      ∫ z, J.loss (p.1,z) p.2 ∂κ p.1) := by
    let ν' : Kernel (ℝ × (RowIndex d × ℝ)) Ω := κ.comap Prod.fst measurable_fst
    change Measurable (fun p => ∫ z, J.loss (p.1,z) p.2 ∂ν' p)
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_kernel_prod_right
    exact (J.measurable_loss.comp (((measurable_fst.comp measurable_fst).prodMk
      measurable_snd).prodMk (measurable_snd.comp measurable_fst))).stronglyMeasurable
  have hr : ∀ᵐ k ∂brillouin, ∀ᵐ r ∂ν, (∫ z, J.loss (k,z) r ∂κ k) ≤ rawLoss k r := by
    apply (Measure.ae_ae_comm (p := fun k r =>
      (∫ z, J.loss (k,z) r ∂κ k) ≤ rawLoss k r)
      (measurableSet_le hm (rawLoss_measurable d))).mpr
    exact .of_forall fun r => J.row_loss hh ht hq r.1 r.2
  filter_upwards [hr] with k hk
  filter_upwards [hk] with r hr
  have hi : Integrable (fun z => J.loss (k,z) r) (κ k) :=
    (integrable_const (2:ℝ)).mono'
      ((J.measurable_loss_at k).comp measurable_prodMk_right).aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_eq_abs]; exact J.loss_bound _ _)
  have hi' : Integrable (fun z => J.phase (k,z) r ^ 2) (κ k) := by
    refine (hi.const_mul 2).mono'
      (((J.measurable_phase_at k).comp measurable_prodMk_right).pow_const _).aestronglyMeasurable
      (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact J.phase_sq_le _ _
  refine ⟨hr,(integral_mono hi' (hi.const_mul 2) (fun z => J.phase_sq_le _ _)).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hr zero_le_two

end JointRows

end Kpz.Profile.Cut
