import Kpz.Transport.BondMeasure

noncomputable section
open Filter Set Real MeasureTheory Matrix ProbabilityTheory
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
namespace Kpz.Transport

open Kpz.Inputs Kpz.Rows Kpz.Setting
open Kpz.Lax
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

private theorem brillouin_ph (m : ℤ) : (∫ k, ph k m ∂brillouin) = if m=0 then 1 else 0 := by
  by_cases hm : m=0
  · subst m; simp [ph_zero]
  rw [if_neg hm]
  let z : ℂ := -Complex.I * m
  have hz : z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by exact_mod_cast hm)
  have he (k : ℝ) : ph k m = Complex.exp (z*k) := by unfold ph z; congr 1; ring
  have hp : Complex.exp (z*π) = Complex.exp (z*(-π:ℝ)) := by
    rw [show z * (π : ℂ) = m*(-(π*Complex.I)) by dsimp [z]; ring,
      show z * ((-π:ℝ) : ℂ) = m*(π*Complex.I) by push_cast; dsimp [z]; ring,
      Complex.exp_int_mul,Complex.exp_int_mul,Complex.exp_neg_pi_mul_I,Complex.exp_pi_mul_I]
  simp_rw [he]
  rw [brillouin,integral_smul_measure,←intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    integral_exp_mul_complex hz,hp,sub_self,zero_div,smul_zero]

theorem brillouin_phi {A B : Setting.Hs d} (hA : A ∈ L0 d) (hB : B ∈ Loc d) (t : ℝ) :
    (∫ k, (swapBond d).phi A B k t ∂brillouin) = ⟪A,U t B⟫_ℂ := by
  let f (m : ℤ) (k : ℝ) := ph k m * ⟪A,U t (Sh m B)⟫_ℂ
  have hi (m : ℤ) : Integrable (f m) brillouin := by
    apply Integrable.of_bound ((continuous_ph m).mul continuous_const).aestronglyMeasurable ‖⟪A,U t (Sh m B)⟫_ℂ‖
    exact ae_of_all _ fun k => by simp [f,norm_mul,norm_ph]
  have hs : Summable fun m : ℤ => ∫ k, ‖f m k‖ ∂brillouin := by
    simpa [f,norm_mul,norm_ph] using (swapBond d).corr_norm_summable hA hB t
  change (∫ k, ∑' m, f m k ∂brillouin) = _
  rw [←integral_tsum_of_summable_integral_norm hi hs]
  simp only [f,integral_mul_const,brillouin_ph]
  rw [tsum_eq_single 0 (fun m hm => by rw [if_neg hm,zero_mul]),if_pos rfl,one_mul,Sh_zero]

theorem charFun_localCurrent (hH : qᴴ=q) (h0 : q ≠ 0) (hq : trace q=0) (t : ℝ) :
    charFun (localCurrent hH h0 hq) t = ⟪xv q,U t (xv q)⟫_ℂ := by
  have hint : Integrable (fun p : ℝ × ℝ => Complex.exp (t * p.2 * Complex.I)) (jointCurrent hH h0 hq) := by
    apply Integrable.of_bound (by fun_prop) 1
    exact ae_of_all _ fun p => by rw [←Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]
  rw [charFun_apply_real,localCurrent,integral_map measurable_snd.aemeasurable (by fun_prop),
    jointCurrent,Measure.integral_compProd hint]
  change (∫ k, ∫ ω : ℝ, Complex.exp (t*ω*Complex.I) ∂Ik q k ∂brillouin) = _
  simp_rw [←charFun_apply_real]
  simp_rw [charFun_Ik]
  exact brillouin_phi xv_mem_L0 xv_mem_L0.1 t

theorem globalUnitaryGroup : UGroup (U (d := d)) :=
  ⟨ContinuousLinearMap.ext (swapBond d).U_zero,fun s t => ContinuousLinearMap.ext ((swapBond d).U_add s t),(swapBond d).adjoint_U,(swapBond d).continuous_U⟩

end Kpz.Transport

namespace Kpz.Main

open Kpz.CurrentBound Kpz.Fibre Kpz.Inputs Kpz.Rows Kpz.Setting Kpz.ZeroMomentum
open Kpz.Lax Kpz.Transport
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- The spectral theorem for the infinite-volume generator identifies the unnormalized single-bond
current's spectral measure on every Borel set with the Brillouin average times susceptibility. -/
theorem bond_spectral_measure (hH : qᴴ=q) (h0 : q ≠ 0) (hq : trace q=0) :
    ∃ (P : Set ℝ → Setting.Hs d →L[ℂ] Setting.Hs d) (hP : SpecRes U P),
      ENNReal.ofReal (chi q) • localCurrent hH h0 hq = hP.sm (jv q 0) := by
  obtain ⟨P,hP⟩ := Kpz.Inputs.spectral (H := Setting.Hs d) U globalUnitaryGroup
  letI : IsFiniteMeasure (ENNReal.ofReal (chi q) • localCurrent hH h0 hq) := ⟨by
    rw [Measure.smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  refine ⟨P,hP,hP.sm_eq_of_charFun (jv q 0) _ (fun t => ?_)⟩
  have hχ := chi_pos hH h0
  rw [charFun_smul',ENNReal.toReal_ofReal hχ.le,charFun_localCurrent,xv_eq,map_smul,inner_smul_left,inner_smul_right,conj_inv_sqrt]
  have hχ' : ((chi q : ℝ) : ℂ) = (√(chi q):ℝ)*(√(chi q):ℝ) := by rw [←Complex.ofReal_mul,mul_self_sqrt hχ.le]
  have hs : ((√(chi q):ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hχ)
  rw [hχ']; field_simp

theorem physical_cut_identity (hd : 2 ≤ d) (hH : qᴴ=q) (h0 : q ≠ 0) (hq : trace q=0) (t : ℝ) :
    ‖∫ u in (0:ℝ)..t, U u (jv q 0)‖^2/chi q = (∫ ω, kernT t ω ∂localCurrent hH h0 hq) ∧
      (∫ ω, kernT t ω ∂localCurrent hH h0 hq) = (∫ k, 2*(1-chargeCos q k t)/(Dk k)^2 ∂brillouin) ∧
      (∫ k, 2*(1-chargeCos q k t)/(Dk k)^2 ∂brillouin) = bondVariance q t := by
  obtain ⟨h₁,h₂⟩ := cut_kernel_formula hd hH h0 hq t
  refine ⟨?_,h₁,h₂⟩
  change ‖Nt q t‖^2/chi q = _
  rw [norm_Nt_sq hH h0 hq t,h₁,h₂,bondVariance]
  field_simp [(chi_pos hH h0).ne']

end Kpz.Main

