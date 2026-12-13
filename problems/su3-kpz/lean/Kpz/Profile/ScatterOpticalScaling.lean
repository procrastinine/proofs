import Kpz.Profile.ScatterOpticalContinuity
import Kpz.Profile.ScatterOpticalJoint

/-!
# The frequency law as the rescaled momentum varies

The current transform at fixed rescaled momentum grows like the
four-thirds power of time. After division by a quadratic this tends
to zero uniformly at large times, so continuity on compact sets
gives continuity in momentum for the normalized transform.
-/

noncomputable section
open Matrix Filter Set MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile
open Kpz.Setting Kpz.Rows Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {P : ProbabilityMeasure ℝ}

namespace Optical

lemma joint_bound (hp : FrequencyLaw G P) (hg : Function.Even G) (h0 : 0 < G 0)
    {A : ℝ} (ha : ∀ p, G p ≤ A) (κ : ℝ) : TransformBound (joint G P κ) (2*A) := by
  refine ⟨symmetric_joint hp κ,fun t => (joint_kernel hp hg h0 κ t).1,fun t ht => ?_⟩
  rw [(joint_kernel hp hg h0 κ t).2]
  have hA : 0 < A := h0.trans_le (ha 0)
  have hi := Real.rpow_le_one (abs_nonneg _) ht (by norm_num : (0:ℝ) ≤ 4/3)
  refine (mul_le_mul_of_nonneg_left (ha _) (by positivity : 0 ≤ 2*|t|^(4/3:ℝ))).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) hi) hA.le

lemma joint_continuous (hp : FrequencyLaw G P) (hg : Function.Even G) (h0 : 0 < G 0)
    {A : ℝ} (ha : ∀ p, G p ≤ A) (hn : ∀ p, 0 ≤ G p) (hc : Continuous G)
    (κ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 κ, TransformError (joint G P p) (joint G P κ) ε := by
  have hA : 0 < A := h0.trans_le (ha 0)
  let R := 2*A/ε
  have hr : 0 < R := by unfold R; positivity
  let M := (|κ|+1)*R
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (-M) M) hc.continuousOn
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hu (ε/2) (half_pos hε)
  filter_upwards [Metric.ball_mem_nhds κ (by positivity : 0 < min 1 (δ/R))] with p hp' t
  rw [Metric.mem_ball,Real.dist_eq,lt_min_iff,lt_div_iff₀ hr] at hp'
  rw [(joint_kernel hp hg h0 p t).2,(joint_kernel hp hg h0 κ t).2,←mul_sub,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2*|t|^(4/3:ℝ))]
  let u := |t|^(2/3:ℝ)
  have hu' : 0 ≤ u := by unfold u; positivity
  have he2 : u^2 = |t|^(4/3:ℝ) := by
    unfold u; rw [←Real.rpow_mul_natCast (abs_nonneg t)]; norm_num
  have he3 : u^3 = t^2 := by
    unfold u; rw [←Real.rpow_mul_natCast (abs_nonneg t)]
    norm_num [Real.rpow_two]
  change 2*|t|^(4/3:ℝ)*|G (p*u) - G (κ*u)| ≤ _
  rcases le_total u R with hur|hur
  · have hb : |p| ≤ |κ|+1 := by linarith [abs_sub_abs_le_abs_sub p κ]
    have hm {x : ℝ} (hx : |x| ≤ |κ|+1) : x*u ∈ Icc (-M) M := by
      apply abs_le.mp
      rw [abs_mul,abs_of_nonneg hu']
      exact mul_le_mul hx hur hu' (by positivity)
    have hd' : |G (p*u)-G (κ*u)| < ε/2 := by
      rw [←Real.dist_eq]
      exact hd _ (hm hb) _ (hm (by linarith)) (by
        rw [Real.dist_eq,←sub_mul,abs_mul,abs_of_nonneg hu']
        exact (mul_le_mul_of_nonneg_left hur (abs_nonneg _)).trans_lt hp'.2)
    refine (mul_le_mul_of_nonneg_left hd'.le (by positivity)).trans ?_
    linarith [mul_le_mul_of_nonneg_left
      (rpow_quadratic (by norm_num : (0:ℝ) ≤ 4/3) (by norm_num) t) hε.le]
  have hb : |G (p*u)-G (κ*u)| ≤ A := by
    rw [abs_le]
    constructor <;> linarith [ha (p*u),ha (κ*u),hn (p*u),hn (κ*u)]
  have hr' : 2*A ≤ u*ε := (div_le_iff₀ hε).mp hur
  rw [←he2,←he3]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
  linarith [mul_le_mul_of_nonneg_right hr' (sq_nonneg u)]

end Optical

open Optical

namespace StrongLimit

theorem joint_comparison (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) (hp : FrequencyLaw G P) :
    ∃ B D δ : ℝ, 0 < B ∧ 0 < D ∧ 0 < δ ∧
      (∀ κ, TransformBound (joint G P κ) B) ∧
      (∀ k v : ℝ, 0 < v → v ≤ 1 → |k| ≤ Real.pi →
        TransformBound (rescaled (Ik q k) v) B ∧
        TransformError (rescaled (Ik q k) v) (joint G P (k/v^(2/3:ℝ))) (D*v^δ)) := by
  obtain ⟨A,hA,ha⟩ := h.bounded hd hH h0 ht
  obtain ⟨δ,D,hδ,hδ',hD,he⟩ := h.optical_transform hd hH h0 ht
  have heven := h.even hd hH h0 ht
  have hz := h.zero_pos hd hH h0 ht
  have hj := joint_bound hp heven hz ha
  refine ⟨2*A+2*D,D,δ,by linarith,hD,hδ,fun κ => (hj κ).mono (by linarith),?_⟩
  intro k v hv hv' hk
  have hu : TransformError (rescaled (Ik q k) v)
      (joint G P (k/v^(2/3:ℝ))) (D*v^δ) := by
    intro t
    rw [(joint_kernel hp heven hz _ t).2]
    exact (he k v hv hk t).trans
      (mul_le_mul_of_nonneg_left (rpow_quadratic (by linarith) (by linarith) t) (by positivity))
  refine ⟨(hj _).transfer hD.le ?_ finite_kernel (hu.mono
    (mul_le_of_le_one_right hD.le (Real.rpow_le_one hv.le hv' hδ.le))),hu⟩
  exact symmetric_rescale (symmetric_current_zone hH h0 ht hk) _ _

end StrongLimit
end Kpz.Profile
