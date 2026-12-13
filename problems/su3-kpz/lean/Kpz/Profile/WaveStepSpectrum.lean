import Kpz.Profile.WaveStepSum
import Kpz.Profile.WaveStepDyadic
import Kpz.Profile.WaveFrequencyRate
import Kpz.Profile.WaveProjection
import Kpz.Profile.LimitInverse

/-!
# The step response and its limiting spectrum

Write the physical response as a sum of signed intervals in the
spreading coordinate. In the positive exponential convention, the
transform at angular momentum p is i times the charge deficit divided
by p. At the limiting scale it is ipG(p).
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set FourierTransform
open scoped Topology ENNReal

namespace Kpz.Profile.Step

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ : ProbabilityMeasure ℝ}

def finite (q : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) : ℝ → ℝ :=
  discrete (ct q t) (|t|^(2/3:ℝ))

def density (G : ℝ → ℝ) (ξ : ℝ) : ℂ := Complex.I * (angular ξ * G (angular ξ) : ℝ)

lemma charge_mass (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (t : ℝ) :
    HasSum (ct q t) 1 :=
  (Kpz.Setting.ct_sum hH h0 ht t) ▸ (Nonlinear.summable_response hH h0 ht t).hasSum

lemma charge_first (ht : trace q = 0) (t : ℝ) :
    Summable fun m : ℤ => |ct q t m| * |(m:ℝ)| := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
    ((swapBond d).ct_summable ht t)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    (by nlinarith [sq_abs (m:ℝ),sq_nonneg (|(m:ℝ)| - 1)]) (abs_nonneg _)

lemma finite_floor (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    {t : ℝ} (ht' : t ≠ 0) (x : ℝ) :
    finite q t x =
      (∑' m : ℤ, if ⌊|t|^(2/3:ℝ)*x⌋ < m then ct q t m else 0) - (if x < 0 then 1 else 0) :=
  discrete_floor (charge_mass hH h0 ht t) (by positivity) x

lemma finite_memLp (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (t : ℝ) :
    MemLp (fun x => (finite q t x : ℂ)) 2 :=
  discrete_memLp (Nonlinear.summable_response hH h0 ht t) (charge_first ht t) _

lemma finite_transform (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (t : ℝ)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    𝓕⁻ (fun x => (finite q t x : ℂ)) ξ =
      Complex.I * ((1 - chargeCos q (angular ξ / |t|^(2/3:ℝ)) t) / angular ξ : ℝ) :=
  discrete_transform (charge_mass hH h0 ht t) (charge_first ht t) (ct_even t) _ hξ

lemma density_continuous (hc : Continuous G) : Continuous (density G) := by
  unfold density angular
  fun_prop

lemma density_memLp (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) : MemLp (density G) 2 := by
  have hc := (density_continuous h.continuous).aestronglyMeasurable (μ := volume)
  have hi : Integrable fun ξ => G (angular ξ) :=
    (integrable_comp_mul_left_iff G (by positivity : (2:ℝ)*π ≠ 0)).mpr
      (h.integrable hd hH h0 ht)
  rw [memLp_two_iff_integrable_sq_norm hc]
  refine (hi.const_mul 2).mono' (by simp_rw [sq]; exact hc.norm.mul hc.norm) ?_
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (sq_nonneg _),density,norm_mul,Complex.norm_I,
    one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simpa only [mul_pow,sq (G (angular ξ)),mul_assoc (angular ξ ^ 2)] using
    mul_le_mul_of_nonneg_right (h.quadratic_bound hd hH h0 ht (angular ξ))
      (h.nonneg (angular ξ))

lemma transform_error (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (t : ℝ) (hu : MemLp (density G) 2 volume) :
    let v := (finite_memLp hH h0 ht t).toLp _
    let u := hu.toLp _
    ∀ᵐ ξ, ‖(𝓕⁻ v - u : Signal) ξ‖ =
      |chargeCos q (angular ξ / |t|^(2/3:ℝ)) t - response G (angular ξ)| / |angular ξ| := by
  intro v u
  have hi : Integrable (fun x => (finite q t x : ℂ)) :=
    (discrete_integrable (charge_first ht t) _).ofReal
  have hv : ⇑(𝓕⁻ v : Signal) =ᵐ[volume] 𝓕⁻ (fun x => (finite q t x : ℂ)) :=
    inverse_transform hi (finite_memLp hH h0 ht t)
  have hn : ∀ᵐ ξ : ℝ, ξ ≠ 0 := by simp [ae_iff]
  filter_upwards [hn,hv,hu.coeFn_toLp,Lp.coeFn_sub (𝓕⁻ v) u] with ξ hξ hx hy hz
  change u ξ = density G ξ at hy
  rw [hz,Pi.sub_apply,hx,hy,density,finite_transform hH h0 ht _ hξ,← mul_sub,
    ← Complex.ofReal_sub,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_sub_comm (chargeCos _ _ _),← abs_div]
  congr 1
  unfold response
  field_simp [angular_ne hξ]
  ring

lemma charge_rate (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ t : ℝ, t ≠ 0 → ∀ p : ℝ,
      |chargeCos q (p / |t|^(2/3:ℝ)) t - response G p| ≤ p^2 * (C*|t|^(-δ)) := by
  obtain ⟨c,C,hc,hC,he⟩ := h.all_response_rate hd hH h0 ht
  refine ⟨c/3,C,by positivity,hC,?_⟩
  intro t ht' p
  have ha := abs_pos.mpr ht'
  have hh := he c hc le_rfl (|t|^(1/3:ℝ)) (by positivity) p
  rw [scale_square ha,scale_cube ha,scale_rate ha] at hh
  have hct : ct q |t| = ct q t := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h]
    exact funext (ct_neg t)
  have htime (k : ℝ) : chargeCos q k |t| = chargeCos q k t := by
    unfold chargeCos
    exact tsum_congr fun m => congrArg (cos (k*m) * ·) (congrFun hct m)
  rw [htime] at hh
  exact hh

lemma cycles_bound {a C L ξ : ℝ} (hξ : ξ ≠ 0) (hC : 0 < C) (hL : 0 < L)
    (hs : |a| ≤ (angular ξ)^2 * (C/L^2)) (hl : |a| ≤ 2) :
    |a|/|angular ξ| ≤ (2*π*C+1)*|ξ|/L^2 ∧ |ξ| * (|a|/|angular ξ|) ≤ 2*π*C+1 := by
  have hξ' := abs_pos.mpr hξ
  have hz : 0 < 2*π := by positivity
  have hu : |angular ξ| = 2*π*|ξ| := by rw [angular,abs_mul,abs_of_pos hz]
  constructor
  · refine (div_le_div_of_nonneg_right hs (abs_nonneg _)).trans ?_
    rw [← sq_abs (angular ξ),hu]
    field_simp
    linarith
  rw [hu]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hl (by positivity))
    (abs_nonneg ξ)).trans (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
  field_simp
  linarith [Real.pi_gt_three]

theorem spectrum_rate (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) (hu : MemLp (density G) 2 volume) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ t : ℝ, t ≠ 0 →
      let L := |t|^(δ/2)
      let v := (finite_memLp hH h0 ht t).toLp _
      let u := hu.toLp _
      ∀ᵐ ξ, ‖(𝓕⁻ v - u : Signal) ξ‖ ≤ B*|ξ|/L^2 ∧ |ξ| * ‖(𝓕⁻ v - u : Signal) ξ‖ ≤ B := by
  obtain ⟨δ,C,hδ,hC,hb⟩ := charge_rate h hd hH h0 ht
  refine ⟨δ,2*π*C+1,hδ,by positivity,?_⟩
  intro t ht' L v u
  have ha := abs_pos.mpr ht'
  have hn : ∀ᵐ ξ : ℝ, ξ ≠ 0 := by simp [ae_iff]
  filter_upwards [hn,transform_error hH h0 ht t hu] with ξ hξ he
  rw [he]
  refine cycles_bound hξ hC (show 0 < L by unfold L; positivity) ?_ ?_
  · have hL : L^2 = |t|^δ := by
      unfold L
      rw [← Real.rpow_mul_natCast ha.le]
      congr 1
      push_cast
      ring
    simpa only [hL,Real.rpow_neg ha.le,div_eq_mul_inv] using hb t ht' (angular ξ)
  refine (abs_sub _ _).trans ?_
  rw [show (2:ℝ) = 1+1 by norm_num]
  exact add_le_add (chargeCos_bounds hd hH h0 ht _ _) (h.response_bounds hd hH h0 ht _)

end Kpz.Profile.Step
