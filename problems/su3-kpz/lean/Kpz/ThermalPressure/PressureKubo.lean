import Kpz.ThermalPressure.Coefficient
import Kpz.ThermalPressure.EndCovariance

/-!
# The quadratic pressure coefficient as an imaginary-time covariance
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


open Kpz.Yangian.Periodic
variable (H X A : Mat α)

def weightedTrace (z : ℂ) := trace (weight (H + z • X) 1 * A)

def integrand (z : ℂ) (t : ℝ) :=
  trace (weight (H + z • X) (1-t) * X * weight H t * A)

omit [Nonempty α] in
lemma integrand_continuous :
    Continuous (fun p : ℂ × ℝ => integrand H X A p.1 p.2) := by
  let T := (traceLinearMap α ℂ ℂ).toContinuousLinearMap
  refine T.continuous.comp (show Continuous (fun p : ℂ × ℝ =>
    weight (H + p.1 • X) (1-p.2) * X * weight H p.2 * A) from ?_)
  have h₁ : Continuous (fun p : ℂ × ℝ => weight (H + p.1 • X) (1-p.2)) :=
    (continuous_iff_continuousAt.mpr (fun _ =>
      (NormedSpace.exp_analytic (𝕂:=ℂ) _).continuousAt)).comp
      ((continuous_const.sub continuous_snd).smul
        (continuous_const.add (continuous_fst.smul continuous_const)).neg)
  exact ((h₁.mul continuous_const).mul ((continuous_weight H).comp continuous_snd)).mul
    continuous_const

section
open scoped Matrix.Norms.Frobenius
omit [Nonempty α] in
lemma split_derivative (z : ℂ) (t : ℝ) : HasDerivAt (fun s : ℝ => trace (weight (H + z • X) (1-s) * weight H s * A)) (z * integrand H X A z t) t := by
    let K := H + z • X
    have hk : HasDerivAt (fun u : ℝ => weight K (1-u)) (weight K (1-t) * K) t := by
      refine ((hasDerivAt_weight K (1-t)).scomp t ((hasDerivAt_id' t).const_sub 1)).congr_deriv ?_
      simp
    have hh : HasDerivAt (weight H) ((-H)*weight H t) t :=
      hasDerivAt_exp_smul_const' (-H) t
    have he := hasDerivAt_trace (((hk.mul hh).mul_const A))
    refine he.congr_deriv ?_
    rw [← Matrix.mul_assoc (weight K (1-t)) (-H),← Matrix.add_mul,← Matrix.mul_add,
      show K + -H = z • X by unfold K; abel,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,trace_smul,smul_eq_mul]
    rfl

end


private lemma trace_step (z : ℂ) {f g : ℝ → ℂ} (hc : Continuous g)
    (hd : ∀ t, HasDerivAt f (z * g t) t) :
    f 0 - f 1 = -z * ∫ t in (0:ℝ)..1, g t := by
  have hc' : Continuous (fun t => z * g t) := continuous_const.mul hc
  have hx : (∫ t in (0:ℝ)..1, z * g t) = f 1 - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hd t) (hc'.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at hx
  rw [neg_mul,hx,neg_sub]

omit [Nonempty α] in
lemma trace_difference (z : ℂ) :
    weightedTrace H X A z - weightedTrace H X A 0 =
      -z * ∫ t in (0:ℝ)..1, integrand H X A z t := by
  have hf : Continuous (fun t : ℝ => (z,t)) := continuous_const.prodMk continuous_id
  have hc := (integrand_continuous H X A).comp hf
  change Continuous (integrand H X A z) at hc
  have he := trace_step z hc (split_derivative H X A z)
  simp only [sub_zero,sub_self,weight_zero,one_mul,mul_one] at he
  simpa only [weightedTrace,zero_smul,add_zero] using he

omit [Nonempty α] in
lemma trace_derivative (z : ℂ) :
    HasDerivAt (weightedTrace H X A)
      (-(∫ t in (0:ℝ)..1, integrand (H + z • X) X A 0 t)) z := by
  let K := H + z • X
  have hc : Continuous (fun w : ℂ => -(∫ t in (0:ℝ)..1, integrand K X A w t)) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=integrand K X A) (integrand_continuous K X A) 0 1).neg
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (hc.continuousAt.continuousWithinAt (s:={0}ᶜ) (x:=0)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hn : w ≠ 0 := hw
  have he : weightedTrace H X A (z+w) - weightedTrace H X A z =
      weightedTrace K X A w - weightedTrace K X A 0 := by
    simp only [weightedTrace,K,add_smul,zero_smul,add_zero,add_assoc]
  rw [he,trace_difference,smul_eq_mul,neg_mul,mul_neg,inv_mul_cancel_left₀ hn]

omit [Nonempty α] in
lemma no_insertion (z : ℂ) (t : ℝ) :
    integrand (H + z • X) X 1 0 t = weightedTrace H X X z := by
  rw [integrand,zero_smul,add_zero,Matrix.mul_one,trace_mul_comm,
    ← Matrix.mul_assoc,← weight_add,add_sub_cancel,weightedTrace]

lemma generator_derivative (z : ℂ) :
    deriv (generating (-H) (-X)) z = -weightedTrace H X X z / partition H 1 := by
  have hh : generating (-H) (-X) = fun z => weightedTrace H X 1 z / partition H 1 := by
    funext w
    have h : (Fintype.card α : ℂ)⁻¹ ≠ 0 := by positivity
    rw [weightedTrace,generating,ntr,ntr,Matrix.mul_one,mul_div_mul_left _ _ h]
    simp only [exponent,weight,partition,one_smul,smul_neg,neg_add]
  rw [hh,deriv_div_const,(trace_derivative H X 1 z).deriv]
  simp only [no_insertion,intervalIntegral.integral_const,sub_zero,one_smul]

lemma quadratic_kubo :
    secondCoeff (generating (-H) (-X)) = (2:ℂ)⁻¹ * kubo H 1 X X := by
  have he : deriv (generating (-H) (-X)) = fun z =>
      -weightedTrace H X X z / partition H 1 := funext (generator_derivative H X)
  have hf (t : ℝ) : integrand H X X 0 t / partition H 1 = strip H 1 X X t := by
    rw [integrand,zero_smul,add_zero,strip,mul_one,gibbs,imaginary,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,← weight_add]
    rfl
  rw [secondCoeff,he,deriv_div_const,deriv.fun_neg,(trace_derivative H X X 0).deriv,
    zero_smul,add_zero,neg_neg,smul_eq_mul,kubo,← funext hf,intervalIntegral.integral_div]

theorem bare_kubo (η θ : Bond d) (X Y : One d) :
    Tendsto (fun n => kubo (chainH η n) 1
      (loc (0:Fin (edges n+1)) X) (loc (0:Fin (edges n+1)) X)) atTop
      (𝓝 ((2:ℂ) * bare η θ 0 X Y)) := by
  obtain ⟨r,C,h⟩ := common_disk η θ
  have ht : Tendsto edges atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ edges n by unfold edges; omega) tendsto_id
  have hg := (h.quad_limit (mem_ball_self h.radius)
    (siteHom Unit _ X) (siteHom Unit _ Y)).comp ht
  refine (hg.const_mul (2:ℂ)).congr ?_
  intro n
  rw [Function.comp_apply,simple_eq,interior,simple,zero_smul,zero_smul,add_zero,add_zero,
    loc_neg,quadratic_kubo,← mul_assoc,mul_inv_cancel₀ (by norm_num),one_mul]
  rfl

end Kpz.ThermalPressure
