import Kpz.ModeExclusion.FejerArc
import Kpz.Profile.ScatterGaugePacket

/-!
# Sampling the two nodes of a half period

For each fixed offset the error tends to zero. The sinc-squared window
has no finite second moment, but the boundedness of the response gives
an integrable majorant independent of the frequency.
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology Kpz.Transport
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate.Clock
open scoped ENNReal

namespace Kpz.Profile.Gauge.Rectangular

variable {P R L h x y : ℝ} {j : ℕ}


open Matrix
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}

lemma spacing_one (hp : 1 ≤ P) : spacing P ≤ 1 :=
  (spacing_le hp).trans (inv_le_one_of_one_le₀ hp)

lemma node_error (hg : StrongLimit q G) (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0)
    {i : ℕ} (hi : i ≤ 1) (z : ℝ) :
    Tendsto (fun p => component (response G) p p (i*spacing p) z - (-1)^i*response G p)
      atTop (𝓝 0) := by
  obtain ⟨B,hb,hB⟩ := hg.bounded hd hq h₀ ht
  have hc := ((tendsto_rpow_neg_atTop (show (0:ℝ) < 2/3 by norm_num)).const_mul
    (32*B+8)).mul_const (1+z^2)
  rw [mul_zero,zero_mul] at hc
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hc
  filter_upwards [eventually_ge_atTop 1] with p hp
  have hi' : (i:ℝ)*spacing p ≤ 1 :=
    (mul_le_of_le_one_left (spacing_pos hp).le (by exact_mod_cast hi)).trans (spacing_one hp)
  apply (component_error hg hd hq h₀ ht hb hB hp hp hi' z).trans_eq
  rw [show -(2/3:ℝ) = 2/3-4/3 by norm_num, Real.rpow_sub (zero_lt_one.trans_le hp),
    mul_div_assoc]

lemma average_node (hg : StrongLimit q G) (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0)
    {i : ℕ} (hi : i ≤ 1) :
    Tendsto (fun p => average (response G) p p (i*spacing p) - (-1)^i*response G p)
      atTop (𝓝 0) := by
  let F := response G
  let v (p z : ℝ) := component F p p (i*spacing p) z
  let w (p : ℝ) := (-1)^i*F p
  have hb : ∀ p, |F p| ≤ 1 := hg.response_bounds hd hq h₀ ht
  have hv (p : ℝ) : Continuous (v p) := component_continuous hg.response_continuous _ _ _
  have hvi (p : ℝ) : Integrable (fun z => rho z * v p z) :=
    rho_mass.1.mul_bdd (hv p).measurable.aestronglyMeasurable (c:=1)
      (.of_forall fun z => by rw [Real.norm_eq_abs]; exact component_bound hb _ _ _ _)
  have hwi (p : ℝ) : Integrable (fun z => rho z * w p) := rho_mass.1.mul_const _
  have hl : Tendsto (fun p => ∫ z, rho z * v p z - rho z * w p)
      atTop (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => rho z * 2)
      (.of_forall fun p => ((hvi p).sub (hwi p)).aestronglyMeasurable) ?_
      (rho_mass.1.mul_const _) ?_
    · filter_upwards with p
      exact .of_forall fun z => by
        rw [Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_nonneg (rho_nonneg z)]
        apply mul_le_mul_of_nonneg_left _ (rho_nonneg z)
        refine (abs_sub _ _).trans ?_
        have hw : |w p| ≤ 1 := by simpa [w,abs_mul] using hb p
        exact (add_le_add (component_bound hb p p (i*spacing p) z) hw).trans (by norm_num)
    · filter_upwards with z
      have hz := (node_error hg hd hq h₀ ht hi z).const_mul (rho z)
      rw [mul_zero] at hz
      exact hz.congr (fun p => mul_sub _ _ _)
  rw [integral_zero] at hl
  apply hl.congr
  intro p
  rw [integral_sub (hvi p) (hwi p),integral_mul_const,rho_mass.2,one_mul]
  rfl

end Kpz.Profile.Gauge.Rectangular
