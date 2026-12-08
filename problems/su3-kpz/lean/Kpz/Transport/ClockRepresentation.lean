import Kpz.Transport.MomentumEarly

/-! # Exact time-integral representations for early-clock estimates -/

noncomputable section
open Real Matrix MeasureTheory Set Filter Topology
open scoped Interval
namespace Kpz.Transport

open Kpz.Fibre Kpz.Rows Kpz.Setting Kpz.ZeroMomentum

private lemma kernT_triangular (t w : ℝ) :
    kernT t w = 2*∫ u in (0:ℝ)..t, (t-u)*cos (w*u) := by
  by_cases hw : w = 0
  · subst w
    simp only [kernT,ite_true,zero_mul,cos_zero,mul_one]
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ => t) (g := fun u : ℝ => u) (intervalIntegrable_const) (continuous_id.intervalIntegrable ..)]
    simp; ring
  let F := fun u : ℝ => (t-u)*sin (w*u)/w-cos (w*u)/w^2
  have H : (∫ u in (0:ℝ)..t, (t-u)*cos (w*u)) = F t-F 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ ((by fun_prop : Continuous (fun u : ℝ => (t-u)*cos (w*u))).intervalIntegrable ..)
    intro u _
    have hu := (hasDerivAt_id u).const_mul w
    have hF := ((((hasDerivAt_const u t).sub (hasDerivAt_id u)).mul hu.sin).div_const w).sub
      (hu.cos.div_const (w^2))
    convert hF using 1 <;> first | rfl | (funext z; rfl) | (dsimp [F]; field_simp; ring)
  rw [H,kernT,if_neg hw]
  simp [F]; ring

/-- Fubini's exact triangular time-kernel formula for a finite current measure. -/
theorem integral_kernT_eq_triangular (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) (ht : 0 ≤ t) :
    (∫ w, kernT t w ∂μ) = 2 * ∫ u in (0:ℝ)..t, (t-u)*(charFun μ u).re := by
  let ν := volume.restrict (Ioc 0 t)
  let g := fun u w : ℝ => (t-u)*cos (w*u)
  have hh : ∀ᵐ z : ℝ × ℝ ∂ν.prod μ, z.1 ∈ Ioc 0 t :=
    (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).tendsto_ae.eventually (ae_restrict_mem measurableSet_Ioc)
  have hi : Integrable (Function.uncurry g) (ν.prod μ) := by
    apply (integrable_const t).mono' (by dsimp [g,Function.uncurry]; fun_prop)
    filter_upwards [hh] with z hz
    change ‖(t-z.1)*cos (z.2*z.1)‖ ≤ t
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr hz.2)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hz.2) (abs_cos_le_one _)).trans (by linarith [hz.1])
  simp_rw [kernT_triangular t,intervalIntegral.integral_of_le ht]
  rw [integral_const_mul]
  congr 1
  calc (∫ w, ∫ u, g u w ∂ν ∂μ) = ∫ u, ∫ w, g u w ∂μ ∂ν := (integral_integral_swap hi).symm
       _ = _ := by
         apply integral_congr_ae (ae_of_all _ fun u => ?_)
         simp [g,integral_const_mul,integral_cos_eq_re_charFun]

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

theorem departure_triangular (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    (k t : ℝ) (ht : 0 ≤ t) : departure q k t = Dk k^2 * ∫ u in (0:ℝ)..t, (t-u)*(charFun (Ik q k) u).re := by
  obtain ⟨_,_,hc⟩ := exists_concrete_chain hd
  obtain ⟨X,hI,_,hct⟩ := hc q hH h0 htr
  have H := X.one_sub_Ckt_eq_kern k t
  rw [hI,integral_kernT_eq_triangular _ _ ht] at H
  change 1-∑' x : ℤ, cos (k*x)*ct q t x = _
  unfold Ckt at H; rw [hct] at H
  linarith

theorem spatial_second_triangular (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    (t : ℝ) (ht : 0 ≤ t) : (∑' x : ℤ, (x:ℝ)^2*ct q t x) = 2 * ∫ u in (0:ℝ)..t, (t-u)*(charFun (Ik q 0) u).re := by
  obtain ⟨_,_,hc⟩ := exists_concrete_chainZero hd
  obtain ⟨X,hI,_,hct⟩ := hc q hH h0 htr
  have H := X.X2_formula t ht
  rw [hI,integral_kernT_eq_triangular _ _ ht] at H
  simpa only [X2,hct] using H

theorem departure_difference_triangular (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    (k t : ℝ) (ht : 0 ≤ t) :
    departure q k t - Dk k^2/2*(∑' x : ℤ, (x:ℝ)^2*ct q t x) =
      Dk k^2*∫ u in (0:ℝ)..t, (t-u)*((charFun (Ik q k) u + charFun (Ik q (-k)) u)/2-charFun (Ik q 0) u).re := by
  let F := fun z u : ℝ => (t-u)*(charFun (Ik q z) u).re
  have hF (z : ℝ) : IntervalIntegrable (F z) volume 0 t :=
    (show Continuous (F z) from (continuous_const.sub continuous_id).mul (Complex.continuous_re.comp continuous_charFun)).intervalIntegrable .. 
  have hneg : departure q (-k) t = departure q k t := by simp [departure,neg_mul]
  have hD : Dk (-k) = Dk k := by simp [Dk,neg_div]
  have Hp := departure_triangular hd hH h0 htr k t ht
  have Hn := departure_triangular hd hH h0 htr (-k) t ht
  rw [hneg,hD] at Hn
  have Hs := spatial_second_triangular hd hH h0 htr t ht
  have eqn : (fun u : ℝ => (t-u)*((charFun (Ik q k) u + charFun (Ik q (-k)) u)/2-charFun (Ik q 0) u).re) =
      fun u => (F k u+F (-k) u)/2-F 0 u := by
    funext u; simp [F,Complex.div_ofNat_re]; ring
  rw [eqn,intervalIntegral.integral_sub (((hF k).add (hF (-k))).div_const 2) (hF 0),
    intervalIntegral.integral_div,intervalIntegral.integral_add (hF k) (hF (-k))]
  dsimp [F]; linear_combination Hp/2 + Hn/2 - Dk k^2/2*Hs

/-- A second-difference bound on the current characteristic functions gives the single-clock error. -/
theorem departure_clock_error_of_charFun (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    (k t : ℝ) (ht : 0 ≤ t)
    (H : ∀ u ∈ Icc (0:ℝ) t, ‖(charFun (Ik q k) u + charFun (Ik q (-k)) u)/2 - charFun (Ik q 0) u‖
      ≤ 4*Dk k^2*u + 16*Dk k^2*u^2) :
    |departure q k t - Dk k^2/2*(∑' x : ℤ, (x:ℝ)^2*ct q t x)| ≤ Dk k^4*((2/3)*t^3+(4/3)*t^4) := by
  let D := Dk k
  let g := fun u : ℝ => (charFun (Ik q k) u + charFun (Ik q (-k)) u)/2-charFun (Ik q 0) u
  let p := fun u : ℝ => (t-u)*(4*D^2*u+16*D^2*u^2)
  have hc : Continuous g := ((continuous_charFun.add continuous_charFun).div_const _).sub continuous_charFun
  have hp : Continuous p := by unfold p; fun_prop
  have hR : (∫ u in (0:ℝ)..t, p u) = D^2*((2/3)*t^3+(4/3)*t^4) := by
    let F := fun u : ℝ => D^2*(2*t*u^2-4/3*u^3+16/3*t*u^3-4*u^4)
    have h' : (∫ u in (0:ℝ)..t, p u) = F t - F 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hp.intervalIntegrable ..)
      intro u _
      have Hf : DifferentiableAt ℝ F u := by unfold F; fun_prop
      have hd' : deriv F u = p u := by unfold F p; simp (disch := fun_prop); ring
      exact hd' ▸ Hf.hasDerivAt
    rw [h']; dsimp [F]; ring
  rw [departure_difference_triangular hd hH h0 htr k t ht,abs_mul,abs_of_nonneg (sq_nonneg _)]
  change D^2 * |∫ u in (0:ℝ)..t, (t-u)*(g u).re| ≤ _
  have HB : |∫ u in (0:ℝ)..t, (t-u)*(g u).re| ≤ ∫ u in (0:ℝ)..t, p u := by
    apply (intervalIntegral.abs_integral_le_integral_abs ht).trans
    apply intervalIntegral.integral_mono_on ht (((continuous_const.sub continuous_id).mul (Complex.continuous_re.comp hc)).abs.intervalIntegrable ..)
      (hp.intervalIntegrable ..)
    intro u hu
    change |(t-u)*(g u).re| ≤ p u
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hu.2)]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (H u hu)) (sub_nonneg.mpr hu.2)
  rw [hR] at HB
  exact (mul_le_mul_of_nonneg_left HB (sq_nonneg _)).trans_eq (by change _ = D^4*_; ring)

end Kpz.Transport
