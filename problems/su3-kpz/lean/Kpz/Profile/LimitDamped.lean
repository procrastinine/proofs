import Kpz.Profile.LimitZones

/-!
# Joint moment estimates for a damped phase

A Poisson product has mean equal to a phase times a real damping factor.
The phase uses two approximations to the conserved quantities. A first
moment bound on the discrepancies gives the required precision except
near zero, where second moments alone control the cost.
-/
noncomputable section
open Real Matrix MeasureTheory Filter Set
open scoped Topology
namespace Kpz.Profile

open Kpz.Fibre Kpz.Setting Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- Frequency, scaled spatial and temporal approximants, and damping loss. -/
abbrev PhaseState := ℝ × ℝ × ℝ × ℝ

def dampedCost (x t : ℝ) (μ : Measure PhaseState) : ℝ :=
  ∫ r, 1 - exp (-r.2.2.2) * cos (x*r.2.1 + t*r.2.2.1) ∂μ

/-- Only bounds on the low-momentum conditional law are needed here.
Both approximants have already been multiplied by their scale factors. -/
structure PhaseMoments (q : Matrix (Fin d) (Fin d) ℂ) (C N ε x t k : ℝ)
    (μ : Measure PhaseState) : Prop where
  marginal : μ.map Prod.fst = Sk q k
  discrepancy : Integrable
    (fun r => |-(N^2)*k-r.2.1| + |N^3*r.1-r.2.2.1|) μ
  discrepancy_le : (∫ r, |-(N^2)*k-r.2.1| + |N^3*r.1-r.2.2.1| ∂μ) ≤
    C * Dk k^2 * N^4 * ε * log (2*N)^7 + C / N^27
  second : Integrable (fun r => r.2.1^2 + r.2.2.1^2) μ
  second_le : (∫ r, r.2.1^2 + r.2.2.1^2 ∂μ) ≤ C * Dk k^2 * N^6
  loss : Integrable (fun r => r.2.2.2) μ
  loss_le : (∫ r, r.2.2.2 ∂μ) ≤ C*(1+|x|+|t|) * Dk k^2 * N^4 * ε

variable {C N ε x t k : ℝ} {μ : Measure PhaseState}

lemma damped_pointwise (z : ℝ) {e : ℝ} (he : 0 ≤ e) :
    |1-exp (-e)*cos z| ≤ 2 ∧ |cos z - exp (-e)*cos z| ≤ e := by
  have ha := exp_pos (-e)
  have hb := exp_le_one_iff.mpr (neg_nonpos.mpr he)
  have h₁ : |exp (-e)*cos z| ≤ 1 := by
    rw [abs_mul, abs_of_pos ha]
    exact (mul_le_of_le_one_right ha.le (abs_cos_le_one _)).trans hb
  refine ⟨by rw [abs_le]; constructor <;> linarith only [abs_le.mp h₁], ?_⟩
  rw [← one_sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hb)]
  exact (mul_le_of_le_one_right (sub_nonneg.mpr hb) (abs_cos_le_one _)).trans
    (by linarith only [Real.add_one_le_exp (-e)])

private lemma damped_quadratic {e : ℝ} (he : 0 ≤ e) (x t u v : ℝ) :
    |1-exp (-e)*cos (x*u+t*v)| ≤ (1+|x|+|t|)^2 * (u^2+v^2) + e := by
  refine (abs_sub_le _ (cos (x*u+t*v)) _).trans
    (add_le_add ?_ (damped_pointwise _ he).2)
  rw [abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
  have hx : x^2 ≤ (1+|x|+|t|)^2 := by
    rw [← sq_abs x]
    gcongr
    linarith [abs_nonneg t]
  have ht : t^2 ≤ (1+|x|+|t|)^2 := by
    rw [← sq_abs t]
    gcongr
    linarith [abs_nonneg x]
  nlinarith only [Real.one_sub_sq_div_two_le_cos (x := x*u+t*v), sq_nonneg (x*u-t*v),
    mul_le_mul_of_nonneg_right hx (sq_nonneg u), mul_le_mul_of_nonneg_right ht (sq_nonneg v)]

private lemma damped_linear {e : ℝ} (he : 0 ≤ e) (x t a b u v : ℝ) :
    |(1-cos (x*a+t*b)) - (1-exp (-e)*cos (x*u+t*v))| ≤
      (1+|x|+|t|) * (|a-u|+|b-v|) + e := by
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  refine (abs_sub_le _ (cos (x*u+t*v)) _).trans
    (add_le_add ((abs_cos_sub_cos_le _ _).trans ?_) (damped_pointwise _ he).2)
  rw [show x*a+t*b-(x*u+t*v) = x*(a-u)+t*(b-v) by ring, mul_add (1+|x|+|t|)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg t]) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg x]) (abs_nonneg _))

lemma dampedCost_le_two [IsProbabilityMeasure μ] (x t : ℝ)
    (hl : ∀ᵐ r ∂μ, 0 ≤ r.2.2.2) : |dampedCost x t μ| ≤ 2 := by
  rw [dampedCost, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const (2:ℝ)) ?_).trans_eq (by simp)
  filter_upwards [hl] with r he
  rw [Real.norm_eq_abs]
  exact (damped_pointwise _ he).1

lemma PhaseMoments.quadratic [IsProbabilityMeasure μ] (h : PhaseMoments q C N ε x t k μ)
    (hl : ∀ᵐ r ∂μ, 0 ≤ r.2.2.2) (hC : 0 < C) (hn : 1 ≤ N) (hε : ε ≤ 1) :
    |dampedCost x t μ| ≤ 2*C*(1+|x|+|t|)^2*N^6*Dk k^2 := by
  let T := 1+|x|+|t|
  have hT : 1 ≤ T := by unfold T; linarith [abs_nonneg x,abs_nonneg t]
  have hT' := zero_lt_one.trans_le hT
  have hN := zero_lt_one.trans_le hn
  rw [dampedCost, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((h.second.const_mul (T^2)).add h.loss) ?_).trans ?_
  · filter_upwards [hl] with r he
    rw [Real.norm_eq_abs]
    exact damped_quadratic he _ _ _ _
  · simp only [Pi.add_apply]
    rw [integral_add (h.second.const_mul (T^2)) h.loss, integral_const_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left h.second_le (sq_nonneg T)) h.loss_le).trans ?_
    have hu : C*T*Dk k^2*N^4*ε ≤ C*T^2*Dk k^2*N^6 := by
      refine (mul_le_of_le_one_right (by positivity) hε).trans ?_
      have ht : T ≤ T^2 := by nlinarith
      gcongr
      norm_num
    unfold T at *
    linarith only [hu]

lemma PhaseMoments.linear [IsProbabilityMeasure μ] (h : PhaseMoments q C N ε x t k μ)
    (hl : ∀ᵐ r ∂μ, 0 ≤ r.2.2.2) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    (hC : 0 < C) (hN : 0 < N) (hε : 0 < ε) (hlog : 1 ≤ log (2*N)) :
    |1 - cos (x*N^2*k) * chargeCos q k (t*N^3) - dampedCost x t μ| ≤
      2*C*(1+|x|+|t|)*N^4*ε*log (2*N)^7*Dk k^2 + 2*C*(1+|x|+|t|)/N^27 := by
  let T := 1+|x|+|t|
  have hT : 0 < T := by unfold T; positivity
  have hi : Integrable (fun r : PhaseState => 1-cos (x*(-(N^2)*k)+t*(N^3*r.1))) μ :=
    (integrable_const _).sub (cosine_integrable (by fun_prop))
  have hj : Integrable
      (fun r => 1-exp (-r.2.2.2) * cos (x*r.2.1 + t*r.2.2.1)) μ := by
    refine (integrable_const (2:ℝ)).mono' (by fun_prop) ?_
    filter_upwards [hl] with r he
    rw [Real.norm_eq_abs]
    exact (damped_pointwise _ he).1
  rw [← phase_conditioned hH h0 htr N x t k, ← h.marginal,
    integral_map measurable_fst.aemeasurable (by fun_prop), dampedCost,
    ← integral_sub hi hj, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((h.discrepancy.const_mul T).add h.loss) ?_).trans ?_
  · filter_upwards [hl] with r he
    rw [Real.norm_eq_abs]
    exact damped_linear he _ _ _ _ _ _
  · simp only [Pi.add_apply]
    rw [integral_add (h.discrepancy.const_mul T) h.loss, integral_const_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left h.discrepancy_le hT.le) h.loss_le).trans ?_
    have hu : C*T*Dk k^2*N^4*ε ≤ C*T*Dk k^2*N^4*ε*log (2*N)^7 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlog)
    have hv : 0 ≤ C*T/N^27 := by positivity
    unfold T at *
    simp only [div_eq_mul_inv] at hv ⊢
    linarith only [hu,hv]

/-- The coefficient in the phase estimate includes the physical quadratic
bound as well as the contribution of the approximants. -/
private lemma phase_pointwise [IsProbabilityMeasure μ]
    (h : PhaseMoments q C N ε x t k μ) (hl : ∀ᵐ r ∂μ, 0 ≤ r.2.2.2)
    (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    (hC : 0 < C) (hn : 1 ≤ N) (hε : 0 < ε) (hu : ε ≤ 1) (hlog : 1 ≤ log (2*N))
    (hD : 0 < Dk k)
    (hf : ‖(1 - cos (x*N^2*k) * chargeCos q k (t*N^3)) / Dk k^2‖ ≤
      2*(x*N^2)^2 + (t*N^3)^2) :
    let F := (3 + 2*C)*(1+|x|+|t|)^2
    let E := |1 - cos (x*N^2*k) * chargeCos q k (t*N^3) - dampedCost x t μ|
    E ≤ F*N^4*ε*log (2*N)^7*Dk k^2 + F/N^27 ∧ E ≤ F*N^6*Dk k^2 := by
  let T := 1+|x|+|t|
  have hT : 1 ≤ T := by unfold T; linarith [abs_nonneg x,abs_nonneg t]
  have hT' := zero_lt_one.trans_le hT
  have hN := zero_lt_one.trans_le hn
  have hlog' := zero_lt_one.trans_le hlog
  have hc : 2*C*(1+|x|+|t|) ≤ (3 + 2*C)*(1+|x|+|t|)^2 := by
    have ht : 1+|x|+|t| ≤ (1+|x|+|t|)^2 := by change T ≤ T^2; nlinarith
    gcongr
    linarith
  constructor
  · refine (h.linear hl hH h0 htr hC hN hε hlog).trans ?_
    gcongr
  · rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hD),
      div_le_iff₀ (sq_pos_of_pos hD)] at hf
    refine (abs_sub _ _).trans ((add_le_add hf (h.quadratic hl hC hn hu)).trans ?_)
    have hx : (x*N^2)^2 ≤ T^2*N^6 := by
      rw [mul_pow, ← sq_abs x, ← pow_mul]
      have hx : |x| ≤ T := by unfold T; linarith [abs_nonneg t]
      gcongr
      norm_num
    have ht : (t*N^3)^2 ≤ T^2*N^6 := by
      rw [mul_pow, ← sq_abs t, ← pow_mul]
      have ht : |t| ≤ T := by unfold T; linarith [abs_nonneg x]
      gcongr
    unfold T at *
    linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg (Dk k)),
      mul_le_mul_of_nonneg_right ht (sq_nonneg (Dk k))]

/-- Integrate the damped approximation with the physical singular weight. -/
def dampedMean (N x t : ℝ) (ν : ℝ → ProbabilityMeasure PhaseState) : ℝ :=
  (∫ k, dampedCost x t (ν k) / Dk k^2 ∂brillouin) / N^2

theorem phase_damped_error (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    (hC : 0 < C) (hn : 1 ≤ N) (hε : 0 < ε) (hu : ε ≤ 1) (hlog : 1 ≤ log (2*N))
    {K : ℝ} (hK : 1 ≤ K) (hK' : K ≤ N^(1/10:ℝ)) {ν : ℝ → ProbabilityMeasure PhaseState}
    (hm : AEMeasurable (fun k => dampedCost x t (ν k)) brillouin)
    (hl : ∀ᵐ k ∂brillouin, ∀ᵐ r ∂(ν k : Measure PhaseState), 0 ≤ r.2.2.2)
    (hs : ∀ᵐ k ∂brillouin, |k| ≤ N^(-2+1/10:ℝ) → PhaseMoments q C N ε x t k (ν k)) :
    |phaseMean q N x t - dampedMean N x t ν| ≤
      21*(3 + 2*C)*(1+|x|+|t|)^2 * (K⁻¹ + K*ε*log (2*N)^7) := by
  have hN := zero_lt_one.trans_le hn
  have ht : 1 ≤ 1+|x|+|t| := by linarith [abs_nonneg x,abs_nonneg t]
  have hF : 1 ≤ (3+2*C)*(1+|x|+|t|)^2 :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ ht)
  rw [mul_assoc 21 (3+2*C)]
  apply scaled_zone_error hn hK hK' hε hF (phase_integrable hd hH h0 htr _ _) hm
  filter_upwards [hl,hs,ae_brillouin_Dk,phase_quotient_bound hd hH h0 htr (x*N^2) (t*N^3)]
    with k hl' hs' hD hf
  constructor
  · have h₁ := dampedCost_le_two x t hl'
    have h₂ : |cos (x*N^2*k) * chargeCos q k (t*N^3)| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans
        (chargeCos_bounds hd hH h0 htr _ _)
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h₁, abs_le.mp h₂]
  · intro hk
    have hk' : |k| ≤ N^(-2+1/10:ℝ) := by
      apply hk.trans
      rw [div_le_iff₀ (sq_pos_of_pos hN), ← Real.rpow_natCast N 2, ← Real.rpow_add hN]
      norm_num
      exact hK'
    exact phase_pointwise (hs' hk') hl' hH h0 htr hC hn hε hu hlog hD hf

end Kpz.Profile
