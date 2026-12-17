import Kpz.ModeExclusion.FejerDensity
import Kpz.Profile.ScatterGaugeWindow

/-!
# Resolving the two translates of the sinc density
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology Kpz.Transport
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate.Clock
open scoped ENNReal

namespace Kpz.Profile.Gauge.Rectangular

variable {P R L h x y : ℝ} {j : ℕ}


lemma translate_integrable (hL : 0 < L) (x : ℝ) :
    Integrable (fun p => L * rho (L*(p-x))) :=
  (((integrable_comp_mul_left_iff rho hL.ne').mpr rho_mass.1).comp_sub_right x).const_mul L

lemma translate_scale (hL : 0 < L) (x : ℝ) (g : ℝ → ℝ) :
    (∫ p, L * rho (L*(p-x))*g p) = ∫ z, rho z * g (x+z/L) := by
  let u (z : ℝ) := rho z * g (x+z/L)
  calc
    _ = L * ∫ p, u (L*(p-x)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun p => ?_)
      dsimp [u]
      rw [mul_div_cancel_left₀ _ hL.ne',add_sub_cancel,mul_assoc]
    _ = L * ∫ p, u (L*p) := by
      rw [integral_sub_right_eq_self (fun y => u (L*y)) x]
    _ = _ := by
      rw [Measure.integral_comp_mul_left,smul_eq_mul,abs_of_pos (inv_pos.mpr hL),
        ← mul_assoc,mul_inv_cancel₀ hL.ne',one_mul]

lemma packet_nonneg (P R p : ℝ) : 0 ≤ packetDensity P R p :=
  div_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (rho_nonneg _))
    (mul_nonneg (sq_nonneg _) (rho_nonneg _))) (by norm_num)

lemma packet_integrable (P : ℝ) (hR : 0 < R) : Integrable (packetDensity P R) := by
  have hL := pow_pos hR 2
  unfold packetDensity
  simpa only [sub_neg_eq_add,Pi.add_apply] using
    ((translate_integrable hL (-P)).add (translate_integrable hL P)).div_const 2

lemma packet_integral (P : ℝ) (hR : 0 < R) {g : ℝ → ℝ} (hm : Measurable g)
    (hb : ∀ p, |g p| ≤ 1) (he : ∀ p, g (-p) = g p) :
    (∫ p, packetDensity P R p * g p) =
      ∫ z, rho z * ((g (P+z/R^2)+g (P-z/R^2))/2) := by
  have hL := pow_pos hR 2
  have hi (x : ℝ) := (translate_integrable hL x).mul_bdd hm.aestronglyMeasurable (c:=1)
    (.of_forall fun k => by rw [Real.norm_eq_abs]; exact hb k)
  have hq (x : ℝ) := rho_mass.1.mul_bdd
    (show Measurable (fun z => g (x+z/R^2)) by fun_prop).aestronglyMeasurable (c:=1)
      (.of_forall fun k => by rw [Real.norm_eq_abs]; exact hb _)
  have hx (z : ℝ) : g (P-z/R^2) = g (-P+z/R^2) := by
    rw [←he (P-z/R^2),neg_sub,sub_eq_neg_add]
  have el (p : ℝ) : packetDensity P R p * g p =
      (R^2 * rho (R^2*(p- -P))*g p + R^2 * rho (R^2*(p-P))*g p)/2 := by
    rw [packetDensity,div_mul_eq_mul_div,add_mul,sub_neg_eq_add]
  have er (z : ℝ) : rho z * ((g (P+z/R^2)+g (P-z/R^2))/2) =
      (rho z*g (P+z/R^2)+rho z*g (-P+z/R^2))/2 := by
    rw [hx,mul_div_assoc',mul_add]
  simp_rw [el,er]
  rw [integral_div,integral_div,integral_add (hi (-P)) (hi P),integral_add (hq P) (hq (-P)),
    translate_scale hL,translate_scale hL,add_comm]

lemma packet_mass (P : ℝ) (hR : 0 < R) : (∫ p, packetDensity P R p) = 1 := by
  simpa [show ((1:ℝ)+1)/2 = 1 by norm_num,rho_mass.2] using
    packet_integral P hR (g:=fun _ => 1) measurable_const (fun _ => le_of_eq abs_one) (fun _ => rfl)

end Kpz.Profile.Gauge.Rectangular
