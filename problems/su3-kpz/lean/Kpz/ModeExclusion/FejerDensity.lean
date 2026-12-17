import Kpz.ModeExclusion.FejerMass

/-!
# The ordinary Lebesgue densities of the rectangular tests
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology Kpz.Transport
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate.Clock
open scoped ENNReal

namespace Kpz.Profile.Gauge.Rectangular

variable {P R L h x y : ℝ} {j : ℕ}


def rho (p : ℝ) := sinc (p/2)^2/(2*π)

def density (j : ℕ) (P R p : ℝ) := weight 1 p / (2*π) * spectrum j P R p

def packetDensity (P R p : ℝ) :=
  (R^2*rho (R^2*(p+P)) + R^2*rho (R^2*(p-P))) / 2

lemma fromMomentum {X : ℝ → ℝ} (hi : Integrable X momentumMeasure) :
    Integrable (fun p => weight 1 p / (2*π) * X p) ∧
    (∫ p, weight 1 p / (2*π) * X p) = ∫ p, X p ∂momentumMeasure := by
  have hm : Measurable (fun k => ENNReal.ofReal (weight 1 k / (2*π))) := by
    unfold weight
    fun_prop
  have hn (k : ℝ) : 0 ≤ weight 1 k / (2*π) := div_nonneg (weight_nonneg _ _) (by positivity)
  rw [momentumMeasure,integrable_withDensity_iff_integrable_smul' hm (by simp)] at hi
  rw [momentumMeasure,integral_withDensity_eq_integral_toReal_smul hm (by simp)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hn _)] at hi ⊢
  exact ⟨hi,trivial⟩

lemma density_chord {p : ℝ} (hp : p ≠ 0) (L : ℝ) :
    weight 1 p / (2*π) * ‖1-phase (L*p)‖^2 = L^2 * rho (L*p) := by
  rw [(Window.chord_cost L p).1,← sinc_chord,weight,show (-1-1:ℝ) = -2 by norm_num,
    Real.rpow_neg (abs_nonneg _),Real.rpow_two,sq_abs,rho]
  field_simp

lemma rho_nonneg (p : ℝ) : 0 ≤ rho p := by unfold rho; positivity

lemma rho_mass : Integrable rho ∧ (∫ p, rho p) = 1 := by
  obtain ⟨hi,hm⟩ := fromMomentum (chord_mass 1).1
  have he : rho =ᵐ[volume] (fun p => weight 1 p / (2*π) * ‖1-phase (1*p)‖^2) := by
    filter_upwards [volume.ae_ne (0:ℝ)] with p hp
    rw [density_chord hp,one_pow,one_mul,one_mul]
  refine ⟨hi.congr he.symm,?_⟩
  rw [integral_congr_ae he,hm,(chord_mass 1).2,abs_one]

lemma density_nonneg (j : ℕ) (P R p : ℝ) : 0 ≤ density j P R p := by
  unfold density spectrum pairWeight
  have hw := weight_nonneg 1 p
  have h1 := fejer_nonneg j (R^2/j*(p+P))
  have h2 := fejer_nonneg j (R^2/j*(p-P))
  positivity

lemma density_mass (P : ℝ) (hR : 0 < R) (hj : 0 < j) :
    Integrable (density j P R) ∧ (∫ p, density j P R p) = 1 := by
  obtain ⟨hi,hm⟩ := spectrum_mass P hR hj
  exact ⟨(fromMomentum hi).1,(fromMomentum hi).2.trans hm⟩

lemma tendsto_density (P : ℝ) (hR : 0 < R) {p : ℝ} (hp : p ≠ 0) :
    Tendsto (fun j : ℕ => density j P R p) atTop (𝓝 (packetDensity P R p)) := by
  have he := (((cell_small (R^2) p).pow 2).mul
    ((fejer_limit (R^2) (p+P)).add (fejer_limit (R^2) (p-P)))).mul_const (R^2/(4*π))
  rw [one_pow,one_mul,show (sinc (R^2*(p+P)/2)^2+sinc (R^2*(p-P)/2)^2)*(R^2/(4*π)) =
    packetDensity P R p by unfold packetDensity rho; ring] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with j hj
  have hj' : (j:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  simp only [density,spectrum,← mul_assoc (weight _ _ / _),density_chord hp,rho,pairWeight]
  field_simp
  ring

end Kpz.Profile.Gauge.Rectangular
