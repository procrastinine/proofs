import Kpz.Transport.BondMeasure
import Kpz.Transport.LogAverageKernel
import Kpz.Transport.MomentsHigh

noncomputable section
open Filter Set Real MeasureTheory Matrix
open scoped Topology ENNReal
namespace Kpz.Transport

theorem tail_power_comparison {μ : Measure ℝ} {h a b : ℝ} (hh : 0 < h) (hab : a ≤ b)
    (hi : IntegrableOn (fun x : ℝ => |x|^b) {x : ℝ | h ≤ |x|} μ) :
    (∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|^a ∂μ) ≤ h^(a-b)*(∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|^b ∂μ) := by
  rw [←integral_const_mul]
  apply integral_mono_of_nonneg (ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg _) _) (hi.const_mul _)
  filter_upwards [ae_restrict_mem (measurableSet_le measurable_const continuous_abs.measurable)] with x hx
  change h ≤ |x| at hx
  conv_lhs => rw [show a=(a-b)+b by ring]
  rw [Real.rpow_add (hh.trans_le hx)]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (abs_nonneg _) _)
  exact Real.rpow_le_rpow_of_nonpos hh hx (sub_nonpos.mpr hab)

theorem tail_inv_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] {h : ℝ} (hh : 0 < h) :
    IntegrableOn (fun ω : ℝ => |ω|^(-1:ℝ)) {ω : ℝ | h ≤ |ω|} μ := by
  apply (integrable_const h⁻¹).mono' ((continuous_abs.measurable.pow measurable_const).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (measurableSet_le measurable_const continuous_abs.measurable)] with x hx
  simpa [Real.norm_eq_abs, Real.rpow_neg_one] using inv_anti₀ hh (show h ≤ |x| from hx)

end Kpz.Transport
namespace Kpz.LaxChain

open Kpz.Fibre Kpz.Setting Kpz.ZeroMomentum
open Kpz.Transport

/-- **lem:current-moments(iv)**: power-law inverse first- and second-moment tails of `I_k`, for every
`k` and every chain with constants `c`. -/
theorem current_inverse_tails (c : LConsts) {α : ℝ} (hα : 0 < α) (hα' : α < 2/3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : LChain c H) (k h : ℝ), 0 < h →
    (∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂X.I k) ≤ C*h^(α-1) ∧
    (∫ ω in {ω : ℝ | h ≤ |ω|}, (ω^2)⁻¹ ∂X.I k) ≤ C*h^(α-2) := by
  obtain ⟨M,H⟩ := current_negative_moment_bound c (r := -α) (by linarith) (by linarith)
  refine ⟨max 0 M,le_max_left _ _,fun H' _ _ _ X k h hh => ?_⟩
  obtain ⟨hi,hm⟩ := H H' X k
  have hg := setIntegral_le_integral (s := {x : ℝ | h ≤ |x|}) hi (ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg _) _)
  have hb := (hg.trans hm).trans (le_max_right 0 M)
  have T (a : ℝ) (ha : a ≤ -α) := (tail_power_comparison hh ha hi.integrableOn).trans
    (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hh.le _))
  have h₁ := T (-1) (by linarith)
  have h₂ := T (-2) (by linarith)
  constructor
  · simpa only [Real.rpow_neg_one,show -1- -α=α-1 by ring,mul_comm] using h₁
  · simpa only [Real.rpow_neg (abs_nonneg _),Real.rpow_two,sq_abs,show -2- -α=α-2 by ring,mul_comm] using h₂

/-- **lem:current-moments(vi)**: endpoint bounds on the inverse first and second current-moment tails,
and on the charge departure `1 - C(k,t)`, for every `k` and every chain with constants `c`. -/
theorem current_inverse_endpoint (c : LConsts) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : LChain c H) (k : ℝ),
    (∀ h : ℝ, 0<h → h≤exp (-1) →
      (∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂X.I k) ≤ C*h^(-(1:ℝ)/3)*exp (C*Phi (log (1/h))) ∧
      (∫ ω in {ω : ℝ | h ≤ |ω|}, (ω^2)⁻¹ ∂X.I k) ≤ C*h^(-(4:ℝ)/3)*exp (C*Phi (log (1/h)))) ∧
    ∀ t : ℝ, exp 1 ≤ t → 1-Ckt X k t ≤ C*(Dk k)^2*t^((4:ℝ)/3)*exp (C*Phi (log t)) := by
  obtain ⟨V,hV,T⟩ := Rbar_tail c
  obtain ⟨U,hU,H⟩ := departure_upper c
  let C := max V U
  have hVC : V ≤ C := le_max_left _ _
  have hUC : U ≤ C := le_max_right _ _
  refine ⟨C,hV.trans hVC,fun H' _ _ _ X k => ?_⟩
  haveI := X.isFiniteMeasure_I k
  constructor
  · intro h hh he
    let L := log (1/h)
    have hL : exp (-L)=h := by simp [L,one_div,log_inv,exp_log hh]
    have hL1 : 1 ≤ L := by rw [←hL, exp_le_exp] at he; linarith
    have hpow (p : ℝ) : h^p=exp (-p*L) := by rw [←hL,←exp_mul]; congr 1; ring
    have v := T H' X k L hL1
    rw [hL] at v
    have hfirst : (∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂X.I k) ≤ C*exp (L/3+C*Phi L) := by
      refine v.trans ?_
      gcongr
      exact Phi_nonneg _
    constructor
    · rw [hpow,mul_assoc C,←exp_add]; convert hfirst using 2 <;> dsimp only [L] <;> ring
    · have u := tail_power_comparison (μ := X.I k) hh (show (-2:ℝ) ≤ -1 by norm_num) (tail_inv_integrable _ hh)
      simp only [Real.rpow_neg_one,Real.rpow_neg (abs_nonneg _),Real.rpow_two,Real.rpow_one,sq_abs] at u
      have hu := u.trans (mul_le_mul_of_nonneg_left hfirst (Real.rpow_nonneg hh.le _))
      rw [hpow, mul_left_comm _ C,←exp_add] at hu
      rw [hpow,mul_assoc,←exp_add]
      convert hu using 2 <;> dsimp only [L] <;> ring
  · intro t ht
    have hp := (exp_pos 1).trans_le ht
    have hτ : 1 ≤ log t := (le_log_iff_exp_le hp).mpr ht
    have ht' := H H' X k (log t) hτ
    rw [exp_log hp,←one_sub_Ckt_eq] at ht'
    rw [Real.rpow_def_of_pos hp,mul_assoc (C*(Dk k)^2),←exp_add]
    rw [mul_comm (log t) (4/3)]
    apply ht'.trans
    gcongr
    exact Phi_nonneg _

/-- **lem:current-moments(v)**: Ward's current-kernel identity and the power-law upper bound, for
every `k` and every chain with constants `c`. -/
theorem current_departure_power (c : LConsts) {α : ℝ} (hα : 0 < α) (hα' : α < 2/3) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : LChain c H) (k t : ℝ), 1 ≤ t →
      2*(1-Ckt X k t) = (Dk k)^2*∫ ω, kernT t ω ∂X.I k ∧
      2*(1-Ckt X k t) ≤ M*(Dk k)^2*t^(2-α) := by
  obtain ⟨C,hC,T⟩ := current_inverse_endpoint c
  have small := (tendsto_exp_loss (b := 2/3-α) (by linarith) C).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  obtain ⟨R,hR⟩ := eventually_atTop.mp small
  let Q := max R 1
  let M := max (2*C) (c.ι*(exp Q)^2)
  have hm : 2*C ≤ M := le_max_left _ _
  have hm' : c.ι*(exp Q)^2 ≤ M := le_max_right _ _
  refine ⟨M,(by positivity : 0 ≤ 2*C).trans hm,fun H' _ _ _ X k t ht => ?_⟩
  have hh := X.one_sub_Ckt_eq_kern k t
  refine ⟨by rw [hh]; ring,?_⟩
  have ht0 := zero_lt_one.trans_le ht
  by_cases hQ : Q ≤ log t
  · have hge : exp 1 ≤ t := (le_log_iff_exp_le ht0).mp ((le_max_right R 1).trans hQ)
    have hu := (T H' X k).2 t hge
    have hsm := hR (log t) ((le_max_left R 1).trans hQ)
    change exp (-(2/3-α)*log t+C*Phi (log t)) < 1 at hsm
    have hlog := exp_lt_one_iff.mp hsm
    have hE : exp (C*Phi (log t)) ≤ t^(2/3-α) := by rw [Real.rpow_def_of_pos ht0]; apply exp_le_exp.mpr; linarith
    calc 2*(1-Ckt X k t) ≤ 2*(C*(Dk k)^2*t^(4/3:ℝ)*t^(2/3-α)) := by
            apply mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left hE (by positivity))) (by norm_num)
      _ = (2*C)*(Dk k)^2*t^(2-α) := by rw [show 2-α=(4/3)+(2/3-α) by ring,Real.rpow_add ht0]; ring
      _ ≤ M*(Dk k)^2*t^(2-α) := by gcongr
  · have hsmall : t ≤ exp Q := (log_le_iff_le_exp ht0).mp (le_of_not_ge hQ)
    have hu := departure_quadratic X k t
    change 1-Ckt X k t ≤ _ at hu
    have hpow : 1 ≤ t^(2-α) := Real.one_le_rpow ht (by linarith)
    have hι := c.ι_pos
    calc 2*(1-Ckt X k t) ≤ 2*(c.ι/2*(Dk k)^2*(exp Q)^2) := by
            exact mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le hsmall 2) (by positivity))) (by norm_num)
      _ = (c.ι*(exp Q)^2)*(Dk k)^2*1 := by ring
      _ ≤ M*(Dk k)^2*t^(2-α) := by gcongr

end Kpz.LaxChain

namespace Kpz.Main

open Kpz.Fibre Kpz.Setting Kpz.ZeroMomentum
open Kpz.Transport
variable {d : ℕ} [NeZero d]

/-- The power-law inverse first- and second-current-moment tails hold at every wavevector. -/
theorem current_inverse_tails (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α) (hα' : α < 2/3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ=q → q ≠ 0 → trace q=0 → ∀ k h : ℝ, 0 < h →
    (∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂Ik q k) ≤ C*h^(α-1) ∧
    (∫ ω in {ω : ℝ | h ≤ |ω|}, (ω^2)⁻¹ ∂Ik q k) ≤ C*h^(α-2) := by
  obtain ⟨c, -, hX⟩ := swap_regular hd
  obtain ⟨C, hC, h⟩ := LaxChain.current_inverse_tails (LaxChain.toL c) hα hα'
  refine ⟨C, hC, fun q hqH hq0 hq k => ?_⟩
  obtain ⟨X, -, hI, -, -⟩ := hX q hqH hq0 hq
  exact hI ▸ h _ X k

/-- Endpoint bounds on the inverse first and second current moment tails, and on the charge departure. -/
theorem current_inverse_endpoint (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ=q → q ≠ 0 → trace q=0 → ∀ k : ℝ,
    (∀ h : ℝ, 0<h → h≤exp (-1) →
      (∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂Ik q k) ≤ C*h^(-(1:ℝ)/3)*exp (C*Phi (log (1/h))) ∧
      (∫ ω in {ω : ℝ | h ≤ |ω|}, (ω^2)⁻¹ ∂Ik q k) ≤ C*h^(-(4:ℝ)/3)*exp (C*Phi (log (1/h)))) ∧
    ∀ t : ℝ, exp 1 ≤ t → 1-chargeCos q k t ≤ C*(Dk k)^2*t^((4:ℝ)/3)*exp (C*Phi (log t)) := by
  obtain ⟨c, -, hX⟩ := swap_regular hd
  obtain ⟨C, hC, h⟩ := LaxChain.current_inverse_endpoint (LaxChain.toL c)
  refine ⟨C, hC, fun q hqH hq0 hq k => ?_⟩
  obtain ⟨X, -, hI, -, hct⟩ := hX q hqH hq0 hq
  have he : LaxChain.Ckt X k = fun t => chargeCos q k t := by
    funext t; simp only [LaxChain.Ckt, chargeCos, hct]
  have := h _ X k
  rw [hI, he] at this
  exact this

/-- Ward's current-kernel identity and the power-law upper bound for every physical wavevector. -/
theorem current_departure_power (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α) (hα' : α < 2/3) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ=q → q ≠ 0 → trace q=0 → ∀ k t : ℝ, 1 ≤ t →
      2*(1-chargeCos q k t) = (Dk k)^2*∫ ω, kernT t ω ∂Ik q k ∧
      2*(1-chargeCos q k t) ≤ M*(Dk k)^2*t^(2-α) := by
  obtain ⟨c, -, hX⟩ := swap_regular hd
  obtain ⟨M, hM, h⟩ := LaxChain.current_departure_power (LaxChain.toL c) hα hα'
  refine ⟨M, hM, fun q hqH hq0 hq k t ht => ?_⟩
  obtain ⟨X, -, hI, -, hct⟩ := hX q hqH hq0 hq
  have he : LaxChain.Ckt X k t = chargeCos q k t := by simp only [LaxChain.Ckt, chargeCos, hct]
  have := h _ X k t ht
  rw [hI, he] at this
  exact this

/-- Fractional spatial moment formula for the actual signed charge correlation, with absolute
convergence of the spatial series and integrability of the wavevector integral. -/
theorem spatial_moment_fourier (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ}
    (hH : qᴴ=q) (h0 : q ≠ 0) (hq : trace q=0) {p : ℝ} (hp : 0<p) (hp2 : p<2) (t : ℝ) :
    Summable (fun x : ℤ => |(x:ℝ)|^p*|ct q t x|) ∧
    IntegrableOn (fun k => (1-chargeCos q k t)*weight p k) (Ioi 0) ∧
    momentNormalizer p*(∑' x : ℤ, |(x:ℝ)|^p*ct q t x) =
      ∫ k in Ioi 0, (1-chargeCos q k t)*weight p k := by
  obtain ⟨c,-,hX⟩ := exists_concrete_chain hd
  obtain ⟨X,-,-,hct⟩ := hX q hH h0 hq
  have he (k : ℝ) : chargeCos q k t=Ckt X k t := by simp only [chargeCos,Ckt,hct]
  simp_rw [he]
  refine ⟨by simpa only [hct] using summable_spatialMoment X hp hp2 t,?_,by
    simpa only [spatialMoment,hct] using spatialMoment_formula X hp hp2 t⟩
  let A := max (t^2) 1
  have hA : t^2 ≤ A := le_max_left _ _
  have hA' : 1 ≤ A := le_max_right _ _
  have hw : Measurable (weight p) := continuous_abs.measurable.pow measurable_const
  apply ((kernelMajorant_integrable hp hp2).const_mul A).mono' (((continuous_const.sub (continuous_Ckt X t)).measurable.mul hw).aestronglyMeasurable)
  filter_upwards with k
  change ‖(1-Ckt X k t)*weight p k‖ ≤ A*kernelMajorant p k
  rw [Real.norm_of_nonneg (mul_nonneg (one_sub_Ckt_nonneg X k t) (weight_nonneg _ _)),kernelMajorant,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (weight_nonneg _ _)
  rcases le_total (k^2) 2 with hk | hk
  · rw [min_eq_left hk,mul_comm A]
    have hq2 : 1 - Ckt X k t ≤ (Dk k)^2*t^2 := by
      have h := departure_quadratic X.toL k t
      have e : (LaxChain.toL c).ι = 2 := rfl
      rw [e] at h
      have e' : 1 - Ckt X k t = chainDeparture X.toL k t := rfl
      rw [e']; linarith
    exact hq2.trans (mul_le_mul (Dk_sq_le k) hA (sq_nonneg _) (sq_nonneg _))
  · rw [min_eq_right hk]
    nlinarith [one_sub_Ckt_le_two X k t]
end Kpz.Main

