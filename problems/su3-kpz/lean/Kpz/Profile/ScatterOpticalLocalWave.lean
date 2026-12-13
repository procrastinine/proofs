import Kpz.Profile.ScatterOpticalLocalMeasure
import Kpz.Profile.ScatterOpticalScaling

/-!
# Uniform transform estimate for one bond

At long times the moment theorem gives a power remainder. At short
times the mass of the local current measure is two. The two estimates
give control of the rescaled transform for every time argument.
-/

noncomputable section
open Matrix Filter Set MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile
open Kpz.Setting Kpz.Rows Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum Optical

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}

namespace Optical

private lemma bond_bound (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    {t : ℝ} (hp : 0 < t) :
    0 ≤ bondVariance q t / t^(2/3:ℝ) ∧
      bondVariance q t / t^(2/3:ℝ) ≤ 2*t^(4/3:ℝ) := by
  have he := cut_kernel_formula hd hH h0 ht t
  rw [←he.2,←he.1]
  refine ⟨div_nonneg (integral_nonneg (kernT_nonneg t)) (by positivity),?_⟩
  rw [div_le_iff₀ (by positivity)]
  refine (integral_mono (local_kernel_integrable hH h0 ht t)
    (integrable_const (t^2)) (kernT_le t)).trans_eq ?_
  rw [integral_const,smul_eq_mul,Measure.real,localCurrent_univ hH h0 ht,
    mul_assoc,←Real.rpow_add hp]
  norm_num [Real.rpow_two]

private lemma local_scale {v t δ : ℝ} (hv : 0 < v) (ht : 0 < t) :
    t^(2/3:ℝ)*(t/v)^(-δ) = v^δ*t^((2/3:ℝ)-δ) := by
  rw [Real.div_rpow ht.le hv.le,Real.rpow_neg hv.le,div_inv_eq_mul,
    sub_eq_add_neg,Real.rpow_add ht]
  ring

end Optical

namespace StrongLimit

theorem bond_rate (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 < C ∧ ∀ t : ℝ, 0 < t →
      |bondVariance q t / t^(2/3:ℝ)-momentCoefficient G 1| ≤ C*t^(-δ) := by
  obtain ⟨c,B,hc,hB,hb⟩ := h.moment_rate hd hH h0 ht
    (by norm_num : (0:ℝ) < 1) (by norm_num)
  simp only [Real.rpow_one,mul_one] at hb
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hb.and (eventually_ge_atTop (1:ℝ)))
  have hr := (hT T le_rfl).2
  have hr' : 0 < T := by linarith
  have hm := h.momentCoefficient_pos hd hH h0 ht
    (by norm_num : (0:ℝ) < 1) (by norm_num)
  let δ := min c (1/2)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ c := min_le_left _ _
  let A := 2*T^(4/3:ℝ)+momentCoefficient G 1
  have ha : 0 < A := by unfold A; positivity
  refine ⟨δ,B+A*T^δ,hδ,min_le_right _ _,by positivity,fun t hp => ?_⟩
  rcases le_total T t with hl|hl
  · refine ((hT t hl).1).trans (mul_le_mul (le_add_of_nonneg_right (by positivity))
      ?_ (by positivity) (by positivity))
    exact Real.rpow_le_rpow_of_exponent_le (hr.trans hl) (neg_le_neg hδ')
  obtain ⟨hx,hy⟩ := bond_bound hd hH h0 ht hp
  have hz := Real.rpow_le_rpow hp.le hl (by norm_num : (0:ℝ) ≤ 4/3)
  have hi : |bondVariance q t / t^(2/3:ℝ)-momentCoefficient G 1| ≤ A := by
    rw [abs_le]
    unfold A
    constructor <;> linarith [show 0 < T^(4/3:ℝ) by positivity]
  refine hi.trans ?_
  rw [Real.rpow_neg hp.le,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le hl hδ.le) ha.le).trans
    (le_add_of_nonneg_left hB.le)

theorem local_transform (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 < C ∧ ∀ v : ℝ, 0 < v →
      ∀ t : ℝ, |(∫ x, kernT t x ∂rescaledLocal (localCurrent hH h0 ht) v) -
        momentCoefficient G 1*|t|^(2/3:ℝ)| ≤ C*v^δ*|t|^((2/3:ℝ)-δ) := by
  obtain ⟨δ,C,hδ,hδ',hC,hc⟩ := h.bond_rate hd hH h0 ht
  refine ⟨δ,C,hδ,hδ',hC,fun v hv t => ?_⟩
  by_cases ht' : t = 0
  · rw [ht',zero_kernel,abs_zero,Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0),
      mul_zero,sub_zero,abs_zero]
    positivity
  have hu := abs_pos.mpr ht'
  have hp : 0 < |t|/v := by positivity
  have he : v^(2/3:ℝ) * bondVariance q (|t|/v) =
      (bondVariance q (|t|/v) / (|t|/v)^(2/3:ℝ))*|t|^(2/3:ℝ) := by
    rw [Real.div_rpow hu.le hv.le]
    field_simp
  rw [local_scaled_kernel hd hH h0 ht hv,he,←sub_mul,abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hu.le _)]
  refine (mul_le_mul_of_nonneg_right (hc _ hp) (Real.rpow_nonneg hu.le _)).trans_eq ?_
  rw [mul_assoc,mul_comm ((|t|/v)^(-δ)),local_scale hv hu,mul_assoc]

theorem local_comparison (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ B D δ : ℝ, 0 < B ∧ 0 < D ∧ 0 < δ ∧ TransformBound (localLimit G) B ∧
      ∀ v : ℝ, 0 < v → v ≤ 1 →
        TransformBound (rescaledLocal (localCurrent hH h0 ht) v) B ∧
        TransformError (rescaledLocal (localCurrent hH h0 ht) v) (localLimit G) (D*v^δ) := by
  obtain ⟨δ,D,hδ,hδ',hD,he⟩ := h.local_transform hd hH h0 ht
  have hm := h.momentCoefficient_pos hd hH h0 ht
    (by norm_num : (0:ℝ) < 1) (by norm_num)
  have hj := local_limit_bound hm
  refine ⟨momentCoefficient G 1+2*D,D,δ,by positivity,hD,hδ,hj.mono (by linarith),
    fun v hv hv' => ?_⟩
  have hu : TransformError (rescaledLocal (localCurrent hH h0 ht) v)
      (localLimit G) (D*v^δ) := by
    intro t
    rw [local_limit_kernel hm]
    exact (he v hv t).trans
      (mul_le_mul_of_nonneg_left (rpow_quadratic (by linarith) (by linarith) t) (by positivity))
  exact ⟨hj.transfer hD.le (local_scaled_symmetric hH h0 ht v) finite_kernel
    (hu.mono (mul_le_of_le_one_right hD.le (Real.rpow_le_one hv.le hv' hδ.le))),hu⟩

end StrongLimit
end Kpz.Profile
