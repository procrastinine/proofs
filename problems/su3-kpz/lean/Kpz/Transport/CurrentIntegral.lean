import Kpz.Transport.CurrentSymmetry
/-! Integrated covariance and its two time derivatives. -/
noncomputable section
open Matrix Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
namespace Kpz.Transport

open Kpz.CurrentBound Kpz.Fibre Kpz.Rows Kpz.Setting
open Kpz.Lax
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

private lemma int_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : Continuous f) (t : ℝ) : HasDerivAt (fun b => ∫ s in (0:ℝ)..b, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _) hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

def transferred (q : Matrix (Fin d) (Fin d) ℂ) (m : ℤ) (t : ℝ) := ∫ s in (0:ℝ)..t, U s (jv q m)

lemma transferred_shift (m : ℤ) (t : ℝ) : transferred q m t = Sh m (Nt q t) := by
  have h := (ShL (d:=d) m).intervalIntegral_comp_comm (((swapBond d).continuous_U (jv q 0)).intervalIntegrable (μ:=volume) 0 t)
  simp only [ShL_apply, ← (swapBond d).U_Sh, Sh_jv, zero_add] at h
  exact h

private lemma int_re_inner {v : Hs d} {f : ℝ → Hs d} (hf : Continuous f) (t : ℝ) :
    (⟪v, ∫ s in (0:ℝ)..t, f s⟫_ℂ).re = ∫ s in (0:ℝ)..t, (⟪v, f s⟫_ℂ).re := by
  let L := Complex.reCLM.comp ((innerSL ℂ v).restrictScalars ℝ)
  exact (L.intervalIntegral_comp_comm (hf.intervalIntegrable 0 t)).symm

private lemma current_integrand (m n : ℤ) (a b : ℝ) :
    (⟪U a (jv q m), U b (jv q n)⟫_ℂ).re = currentCorrelation q (m-n) (b-a) := by
  rw [(swapBond d).inner_U_left, ← (swapBond d).U_add, show -a+b=b-a by ring, translated_current]

private lemma transferred_deriv_term (m n : ℤ) (t : ℝ) :
    (⟪U t (jv q m), transferred q n t⟫_ℂ).re = ∫ s in (0:ℝ)..t, currentCorrelation q (m-n) s := by
  rw [transferred,int_re_inner ((swapBond d).continuous_U _) t]
  simp_rw [current_integrand]
  have e (s : ℝ) : currentCorrelation q (m-n) (s-t) = currentCorrelation q (m-n) (t-s) := by
    rw [show s-t = -(t-s) by ring, currentCorrelation_time]
  simp_rw [e]
  rw [intervalIntegral.integral_comp_sub_left (currentCorrelation q (m-n)), sub_self, sub_zero]

theorem hasDerivAt_cutCov (m : ℤ) (t : ℝ) :
    HasDerivAt (cutCov q · m) ((2/chi q)*(∫ s in (0:ℝ)..t, currentCorrelation q m s)) t := by
  have h0 := int_deriv ((swapBond d).continuous_U (jv q 0)) t
  have hm := int_deriv ((swapBond d).continuous_U (jv q m)) t
  change HasDerivAt (transferred q 0) _ t at h0
  change HasDerivAt (transferred q m) _ t at hm
  have der := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h0.inner ℂ hm)).div_const (chi q)
  have s₁ : (⟪transferred q 0 t,U t (jv q m)⟫_ℂ).re = ∫ s in 0..t, currentCorrelation q m s := by
    rw [← inner_conj_symm, Complex.conj_re, transferred_deriv_term,sub_zero]
  have s₂ : (⟪U t (jv q 0),transferred q m t⟫_ℂ).re = ∫ s in 0..t, currentCorrelation q m s := by
    rw [transferred_deriv_term,zero_sub]; simp_rw [currentCorrelation_space]
  change HasDerivAt (fun x => (⟪transferred q 0 x,transferred q m x⟫_ℂ).re/chi q)
    ((⟪transferred q 0 t,U t (jv q m)⟫_ℂ+⟪U t (jv q 0),transferred q m t⟫_ℂ).re/chi q) t at der
  rw [Complex.add_re,s₁,s₂,show (∫ s in (0:ℝ)..t, currentCorrelation q m s) + (∫ s in (0:ℝ)..t, currentCorrelation q m s) = 2*(∫ s in (0:ℝ)..t, currentCorrelation q m s) by ring] at der
  simpa only [transferred_shift, Sh_zero, cutCov, div_mul_eq_mul_div] using der

theorem hasDerivAt_cutCov_deriv (m : ℤ) (t : ℝ) :
    HasDerivAt (deriv (cutCov q · m)) ((2/chi q)*currentCorrelation q m t) t := by
  have h := int_deriv (continuous_currentCorrelation (q:=q) m) t
  convert h.const_mul (2/chi q) using 1
  exact funext fun s => (hasDerivAt_cutCov m s).deriv

/-- The Volterra integral of the actual local-current correlation represents the covariance. -/
theorem cutCov_convolution (m : ℤ) (t : ℝ) :
    cutCov q t m = 2/chi q*(∫ s in (0:ℝ)..t, (t-s)*currentCorrelation q m s) := by
  let f := currentCorrelation q m
  have cf : Continuous f := continuous_currentCorrelation _
  let F (u : ℝ) := (∫ s in (0:ℝ)..u, f s)
  let G (u : ℝ) := (∫ s in (0:ℝ)..u, s*f s)
  have dF (u : ℝ) : HasDerivAt F (f u) u := int_deriv cf u
  have dG (u : ℝ) : HasDerivAt G (u*f u) u := int_deriv (continuous_id.mul cf) u
  have d (u : ℝ) : HasDerivAt (fun v => cutCov q v m - (2/chi q)*(v*F v-G v)) 0 u := by
    have a := (hasDerivAt_cutCov (q:=q) m u).sub ((((hasDerivAt_id u).mul (dF u)).sub (dG u)).const_mul (2/chi q))
    convert a using 1 <;> first | rfl | change 0 = 2/chi q*F u - 2/chi q*(1*F u+u*f u-u*f u) <;> ring
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=t) (fun u _ => d u) (intervalIntegrable_const)
  have z : cutCov q 0 m = 0 := by simp [cutCov,Nt]
  have e : (∫ s in (0:ℝ)..t, (t-s)*f s) = t*F t-G t := by
    simp_rw [sub_mul]; rw [intervalIntegral.integral_sub,intervalIntegral.integral_const_mul]
    · exact (continuous_const.mul cf).intervalIntegrable _ _
    · exact (continuous_id.mul cf).intervalIntegrable _ _
  change cutCov q t m = 2/chi q*∫ s in (0:ℝ)..t, (t-s)*f s
  rw [e]
  simp [z,G] at H
  linarith

/-- The symmetric triangular kernel for all positive and negative times. -/
theorem cutCov_symmetric_kernel (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (m : ℤ) (t : ℝ) :
    cutCov q t m = (∫ s in -|t|..|t|, (|t|-|s|)*currentCorrelation q m s)/chi q := by
  let T := |t|
  let f (s : ℝ) := (T-|s|)*currentCorrelation q m s
  have hT : 0 ≤ T := abs_nonneg _
  have cf : Continuous f := (continuous_const.sub continuous_abs).mul (continuous_currentCorrelation m)
  have he (s : ℝ) : f (-s) = f s := by simp [f,currentCorrelation_time]
  have en : (∫ s in -T..0, f s) = ∫ s in 0..T, f s := by
    have h := intervalIntegral.integral_comp_neg (a:=0) (b:=T) f
    simp only [he,neg_zero] at h; exact h.symm
  have hp : (∫ s in (0:ℝ)..T, f s) = ∫ s in 0..T, (T-s)*currentCorrelation q m s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hT] at hs
    simp [f,abs_of_nonneg hs.1]
  have hct : cutCov q t m = cutCov q T m := by
    rcases le_or_gt 0 t with h|h
    · simp [T,abs_of_nonneg h]
    · simp [T,abs_of_neg h,cut_covariance_formula hH h0 ht,ct_neg]
  change cutCov q t m = (∫ s in -T..T, f s)/chi q
  rw [hct,cutCov_convolution,← intervalIntegral.integral_add_adjacent_intervals
    (cf.intervalIntegrable (μ:=volume) (-T) 0) (cf.intervalIntegrable (μ:=volume) 0 T), en,hp]
  ring

end Kpz.Transport
