import Kpz.YangianEnergy.ComplexTilt

/-!
# Analyticity for families of conserved perturbations

The matrix dimension may vary freely. The perturbation must have
at most linear norm and the expectation must have a polynomially
bounded insertion. We use the geometric rate of the logarithmic
derivative separately, to obtain a disk free of partition zeros.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy


open Kpz.Setting Periodic
open scoped Matrix.Norms.L2Operator


open Filter Topology

namespace Thermodynamic

variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    [∀ n, Nonempty (ι n)] {H W : ∀ n, Mat (ι n)} {B : ℝ}

def Conserved (H W : ∀ n, Mat (ι n)) (B : ℝ) :=
  0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, (H n)ᴴ = H n ∧ (W n)ᴴ = W n ∧
    Commute (H n) (W n) ∧ ‖W n‖ ≤ n*B

namespace Conserved

variable (h : Conserved H W B)
include h

theorem normalized :
    Normalized (fun n => denominator (H n) (W n)) where
  entire := by
    refine ⟨Real.exp B,Real.one_le_exp_iff.mpr h.1,?_⟩
    filter_upwards [h.2] with n hn
    refine ⟨denominator_entire _ _,fun z hz => (norm_denominator hn.1 _ z).trans ?_⟩
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans hn.2.2.2
  origin := h.2.mono fun _ hn => denominator_zero hn.1 _
  real := h.2.mono fun _ hn => denominator_real hn.1 hn.2.1 hn.2.2.1
  slow := by
    intro a ha
    let R := Real.log a / (B+1)
    have hB := h.1
    have hR : 0 < R := div_pos (Real.log_pos ha) (by positivity)
    refine ⟨R,hR,?_⟩
    filter_upwards [h.2] with n hn x hx
    refine (norm_denominator hn.1 _ _).trans ?_
    have hl : R * (B+1) = Real.log a := div_mul_cancel₀ _ (by positivity)
    have he : Real.exp (n * Real.log a) = a^n := by
      rw [Real.exp_nat_mul,Real.exp_log (one_pos.trans ha)]
    rw [← he, Real.exp_le_exp, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ R * (n*B) := mul_le_mul hx hn.2.2.2 (norm_nonneg _) hR.le
      _ ≤ n * Real.log a := by
        rw [← hl]
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hR.le]

theorem insertion {A : ∀ n, Mat (ι n)} {D : ℝ} (hD : 0 ≤ D) (p : ℕ)
    (ha : ∀ᶠ n : ℕ in atTop, ‖A n‖ ≤ D * (n:ℝ)^p) :
    Growth (fun n => numerator (H n) (W n) (A n)) := by
  have hB := h.1
  have he := Real.one_le_exp_iff.mpr hB
  refine ⟨Real.exp B * ((D+1) * 2^p),
    one_le_mul_of_one_le_of_one_le he (one_le_mul_of_one_le_of_one_le (by linarith)
      (one_le_pow₀ (by norm_num))),?_⟩
  filter_upwards [h.2,ha,eventually_ge_atTop 1] with n hn hh hp
  refine ⟨numerator_entire _ _ _,fun z hz => (norm_numerator hn.1 _ _ z).trans ?_⟩
  rw [mul_pow,mul_pow,← Real.exp_nat_mul]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hh.trans ?_) (norm_nonneg _) (by positivity)
  · exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans hn.2.2.2
  · rw [← pow_mul,mul_comm p n,pow_mul]
    have hn' : (n:ℝ) ≤ 2^n := by exact_mod_cast Nat.lt_two_pow_self.le
    have hd : D ≤ (D+1)^n := (by linarith : D ≤ D+1).trans
      (le_self_pow₀ (by linarith) (by omega : n ≠ 0))
    gcongr

theorem pressure_slope {b : ℝ → ℝ} {C q : ℝ} (hc : 0 ≤ C) (hq : 0 < q) (hr : q < 1)
    (hd : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, |x| ≤ 1 →
      |(gibbs (tilt (H n) 1 (W n) x) 1 (W n)).re - n*b x| ≤ C * q^n) :
    PressureSlope (fun n => denominator (H n) (W n)) := by
  refine ⟨fun x => -b x,C,q,hc,hq,hr,?_⟩
  filter_upwards [h.2,hd] with n hn ht x hx
  refine ⟨_,log_denominator_derivative hn.1 hn.2.1 hn.2.2.1 x,?_⟩
  rw [mul_neg,neg_sub_neg,abs_sub_comm]
  exact ht x hx

theorem analytic_insert {A : ∀ n, Mat (ι n)} {D : ℝ} (hD : 0 ≤ D) (p : ℕ)
    (ha : ∀ᶠ n : ℕ in atTop, ‖A n‖ ≤ D * (n:ℝ)^p)
    (hs : PressureSlope (fun n => denominator (H n) (W n)))
    {f : ℕ → ℝ → ℝ} {u : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (he : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      f n x = (gibbs (tilt (H n) 1 (W n) x) 1 (A n)).re)
    (hg : Geometric (Set.Icc (-R) R) f)
    (hu : ∀ x : ℝ, |x| ≤ R → Tendsto (fun n => f n x) atTop (𝓝 (u x))) :
    AnalyticAt ℝ u 0 := by
  obtain ⟨C,q,hC,hq,hr,hd⟩ := hg
  refine h.normalized.analytic_ratio hs (h.insertion hD p ha) hR hC hq hr ?_
    (hd.mono fun _ hn x hx => hn x (abs_le.mp hx)) hu
  filter_upwards [h.2,he] with n hn ht x _
  rw [ht x, numerator_eq hn.1 hn.2.1 hn.2.2.1]

end Conserved
end Thermodynamic
end Kpz.Yangian
