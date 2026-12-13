import Kpz.Headline.TraceLaw
import Kpz.Profile.WaveMomentumWindow

/-!
# Uniform estimates at the singular momentum

At each fixed width, the conditional squared chord of a row is at most
a constant times the square of the continuum momentum. Neither that
constant nor the momentum measure changes with the scaling parameter.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory ComplexConjugate

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.LaxFamily Kpz.Transport Kpz.Rows.Gate Kpz.Profile.Scatter.RectangleModule
open Kpz.Profile.UniformColour.Certificate.Clock
open Kpz.Profile.UniformColour.Certificate.Clock.Data

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}
  {d n : ℕ} [NeZero d] {S : Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {N : ℝ}

lemma ae_chart (hn : 0 < N) {P : ℝ → Prop} (h : ∀ᵐ k ∂brillouin, P k) :
    ∀ᵐ p ∂momentumMeasure, P (chart N p) := by
  have hc : momentumMeasure.map (chart N) = brillouin.withDensity (density N) := chart_measure hn
  apply ae_of_ae_map (chart_measurable N).aemeasurable
  rw [hc]
  exact h.filter_mono (withDensity_absolutelyContinuous _ _).ae_le

lemma chord_sq {u : ℂ} (hu : ‖u‖ = 1) : ‖1-u‖^2 = 2*(1-u.re) := by
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,Complex.normSq_eq_norm_sq,
    hu,one_mul,Complex.conj_re]
  ring

variable [IsMarkovKernel κ]

theorem conditional_mode (J : JointRows hS q Q κ)
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0)
    (a : Fin (d-1)) (z : ℝ × ℝ) (hz : 0 < z.1)
    (hn : 0 < N) (hw : d ≤ N*z.1) :
    ∀ᵐ p ∂momentumMeasure,
      (∫ y, ‖1-modes J N (p,y) a z‖^2 ∂chartKernel κ N p) ≤
        d*rowSize z*p^2 := by
  let i : RowIndex d := (a,⌊N*z.1⌋₊-1)
  have hd : (1:ℝ) ≤ d := by exact_mod_cast S.two_le.trans' (by omega)
  have hi : i.2+1 = ⌊N*z.1⌋₊ := by
    apply Nat.sub_add_cancel
    apply Nat.le_floor
    simpa using hd.trans hw
  have hw' : ((i.2+1:ℕ):ℝ) ≤ N*z.1 := hi ▸ Nat.floor_le (by positivity)
  have ha : ((i.1.val+1:ℕ):ℝ) ≤ N*z.1 := by
    exact (Nat.cast_le.mpr (height_lt a).le).trans hw
  have hW : halfWidth (i.1.val+1) (i.2+1) ≤ N*z.1 := by
    unfold halfWidth
    linarith only [ha,hw']
  filter_upwards [ae_chart hn (J.row_loss hh ht hq i (N*z.2))] with p hp
  simp_rw [fun y => chord_sq (modes_unit J N (p,y) a z),integral_const_mul]
  change 2*(∫ y, 1-(J.F (chart N p,y) i (N*z.2)).re ∂κ (chart N p)) ≤ _
  refine (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  calc
    _ ≤ 2*(d/2*(N*z.1)^2*((N*z.2)^2+(N*z.1)^2)*Dk (chart N p)^2) := by
      have hc : 0 ≤ halfWidth (i.1.val+1) (i.2+1) := by unfold halfWidth; positivity
      gcongr
    _ = d*rowSize z*(Dk (chart N p)^2*N^4) := by unfold rowSize; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (dispersion_bound hn p)
      (by unfold rowSize; positivity)


variable {m : ℕ}

private lemma signed_bound (f : Fin m → ℂ) (hu : ∀ i, ‖f i‖ = 1)
    (L M : List (Fin m)) :
    ‖1 - ∏ i : Fin m, (if i ∈ L then f i else if i ∈ M then conj (f i) else (1:ℂ))‖^2 ≤
      (m:ℝ) * ∑ i, ‖1-f i‖^2 := by
  let g (i : Fin m) := if i ∈ L then f i else if i ∈ M then conj (f i) else (1:ℂ)
  have hu' (i : Fin m) : ‖g i‖ = 1 := by unfold g; split_ifs <;> simp [hu]
  have hd (i : Fin m) : ‖1-g i‖ ≤ ‖1-f i‖ := by
    unfold g
    split_ifs
    · exact le_rfl
    · simpa using (Complex.norm_conj (1-f i)).le
    simp
  have hb (s : Finset (Fin m)) : ‖1-∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖1-f i‖ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s h ih =>
      rw [Finset.prod_insert h, Finset.sum_insert h]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (g i) _).trans (add_le_add (hd i) ?_)
      rw [show g i - g i * (∏ j ∈ s, g j) = g i*(1-∏ j ∈ s, g j) by ring,norm_mul,hu',one_mul]
      exact ih
  refine (pow_le_pow_left₀ (norm_nonneg _) (hb Finset.univ) 2).trans ?_
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun _ => (1:ℝ)) (fun i => ‖1-f i‖)

omit [NeZero d] in
lemma distance_measurable_at {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ}
    (hm : ∀ i z, Measurable (fun y => F y i z))
    (a : Fin m → Fin (d-1)) (r : Fin m → RowLabel) (L M : List (Fin m)) :
    Measurable (distance F a r L M) := by
  unfold distance
  refine (measurable_const.sub (Finset.measurable_prod _ fun i _ => ?_)).norm.pow_const 2
  have hi : Measurable (fun y => F y (a i) ((r i).r,(r i).v)) :=
    hm _ _
  by_cases hl : i ∈ L
  · simpa only [hl,ite_true] using hi
  by_cases hj : i ∈ M
  · simp only [hl,hj,ite_false,ite_true]
    exact continuous_star.measurable.comp hi
  simp only [hl,hj,ite_false]
  exact measurable_const

omit [NeZero d] in
lemma distance_measurable {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ}
    (hm : ∀ i, Measurable (fun z : Ω × (ℝ × ℝ) => F z.1 i z.2))
    (a : Fin m → Fin (d-1)) (r : Fin m → RowLabel) (L M : List (Fin m)) :
    Measurable (distance F a r L M) := by
  exact distance_measurable_at (fun i _ => (hm i).comp measurable_prodMk_right) a r L M

omit [NeZero d] [MeasurableSpace Ω] in
lemma distance_upper {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ} (hu : ∀ y i z, ‖F y i z‖ = 1)
    (a : Fin m → Fin (d-1)) (r : Fin m → RowLabel) (L M : List (Fin m)) (y : Ω) :
    distance F a r L M y ≤ 4 := by
  let g (i : Fin m) := if i ∈ L then F y (a i) ((r i).r,(r i).v) else
    if i ∈ M then conj (F y (a i) ((r i).r,(r i).v)) else (1:ℂ)
  have hg (i : Fin m) : ‖g i‖ = 1 := by unfold g; split_ifs <;> simp [hu]
  have h := norm_sub_le (1:ℂ) (∏ i, g i)
  change ‖1-∏ i, g i‖^2 ≤ 4
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  simp [norm_prod,hg]
  norm_num

def listSize (d : ℕ) (r : Fin m → RowLabel) :=
  (m:ℝ)*∑ i, (d:ℝ)*rowSize ((r i).r,(r i).v)

set_option maxHeartbeats 500000 in
theorem conditional_list (J : JointRows hS q Q κ)
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0)
    (a : Fin m → Fin (d-1)) (r : Fin m → RowLabel) (L M : List (Fin m)) :
    ∀ᶠ N : ℝ in atTop, ∀ᵐ p ∂momentumMeasure,
      (∫ y, distance (modes J N) a r L M (p,y) ∂chartKernel κ N p) ≤ listSize d r*p^2 := by
  have hw : ∀ᶠ N : ℝ in atTop, ∀ i, d ≤ N*(r i).r := by
    apply eventually_all.mpr
    intro i
    filter_upwards [eventually_ge_atTop ((d:ℝ)/(r i).r)] with N hN
    exact (div_le_iff₀ (r i).positive).mp hN
  filter_upwards [hw,eventually_gt_atTop 0] with N hN hn
  let z (i : Fin m) := ((r i).r,(r i).v)
  filter_upwards [ae_all_iff.mpr (fun i => conditional_mode J hh ht hq (a i) (z i)
    (r i).positive hn (hN i))] with p hp
  let f (i : Fin m) (y : Ω) := ‖1-modes J N (p,y) (a i) (z i)‖^2
  have hg : Integrable (fun y => distance (modes J N) a r L M (p,y)) (chartKernel κ N p) := by
    refine (integrable_const (4:ℝ)).mono'
      ((distance_measurable (modes_measurable J N) a r L M).comp
        measurable_prodMk_left).aestronglyMeasurable (.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (by unfold distance; positivity)]
    exact distance_upper (modes_unit J N) a r L M _
  have hi (i : Fin m) : Integrable (f i) (chartKernel κ N p) := by
    have hm : Measurable fun y => modes J N (p,y) (a i) (z i) :=
      by
        have h := (modes_measurable J N (a i)).comp (show Measurable (fun y : Ω => ((p,y),z i)) by fun_prop)
        simpa only [Function.comp_def] using h
    refine (integrable_const (4:ℝ)).mono'
      ((measurable_const.sub hm).norm.pow_const 2).aestronglyMeasurable (.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (by unfold f; positivity)]
    unfold f
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    rw [modes_unit,norm_one]
    norm_num
  have hj := integrable_finsetSum Finset.univ (fun i _ => hi i)
  refine (integral_mono hg (hj.const_mul (m:ℝ)) ?_).trans ?_
  · intro y
    exact signed_bound (fun i => modes J N (p,y) (a i) (z i)) (fun i => modes_unit J N (p,y) (a i) (z i)) L M
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i),listSize,mul_assoc,
    Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hp i) (by positivity)

end Kpz.Headline.Static

