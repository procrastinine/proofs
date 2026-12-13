import Kpz.Profile.WaveStepSpectrum
import Kpz.Profile.WaveStepTest

/-!
# Strong convergence and tests of the charge response

A real representative of the limiting Fourier transform determines
the asymptotic step. The rate for the charge law against an absolutely
continuous test then depends only on the norm of its derivative.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set FourierTransform
open scoped Topology ENNReal

namespace Kpz.Profile.Step

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ : ProbabilityMeasure ℝ}
variable {T : ℝ → ℝ} {r s δ B : ℝ}

def Represents (G T : ℝ → ℝ) : Prop :=
  ∃ u : Signal, ⇑u =ᵐ[volume] density G ∧ ⇑(𝓕 u : Signal) =ᵐ[volume] fun x => (T x : ℂ)

lemma error_ae {v u : Signal} {f : ℝ → ℝ}
    (hv : ⇑v =ᵐ[volume] fun x => (f x : ℂ))
    (hu : ⇑(𝓕 u : Signal) =ᵐ[volume] fun x => (T x : ℂ)) :
    ⇑(𝓕 (𝓕⁻ v - u) : Signal) =ᵐ[volume] fun x => ((f x - T x : ℝ) : ℂ) := by
  rw [fourier_sub,fourier_fourierInv_eq]
  filter_upwards [Lp.coeFn_sub v (𝓕 u),hv,hu] with x hx hy hz
  rw [hx,Pi.sub_apply,hy,hz,Complex.ofReal_sub]

lemma real_norm {v : Signal} {f : ℝ → ℝ} (hv : ⇑v =ᵐ[volume] fun x => (f x : ℂ))
    (r : ℝ) : eLpNorm f (ENNReal.ofReal r) volume =
      eLpNorm (⇑v) (ENNReal.ofReal r) volume := by
  have hm := (Lp.memLp v).aestronglyMeasurable
  have hm' : AEStronglyMeasurable f volume :=
    (Complex.continuous_re.comp_aestronglyMeasurable hm).congr
      (hv.mono fun x hx => by dsimp only at hx ⊢; rw [hx,Complex.ofReal_re])
  exact eLpNorm_congr_norm_ae hm' hm (hv.mono fun x hx => by rw [hx,Complex.norm_real])

def lpFactor (B r : ℝ) := 4*B/(1-2^(-r⁻¹))

lemma lpFactor_pos (hB : 0 < B) (hr : 2 ≤ r) : 0 < lpFactor B r := by
  have hr' := zero_lt_two.trans_le hr
  have hz := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ)<2)
    (neg_neg_of_pos (by positivity : 0 < r⁻¹))
  exact div_pos (by positivity) (sub_pos.mpr hz)

lemma lp_bound (hr : 2 ≤ r) (hB : 0 < B) {t : ℝ} (ht : t ≠ 0)
    {f : ℝ → ℝ} {w : Signal}
    (hw : ⇑(𝓕 w : Signal) =ᵐ[volume] fun x => ((f x - T x : ℝ) : ℂ))
    (hb : ∀ᵐ ξ, ‖w ξ‖ ≤ B*|ξ|/(|t|^(δ/2))^2 ∧ |ξ| * ‖w ξ‖ ≤ B) :
    eLpNorm (f - T) (ENNReal.ofReal r) volume ≤
      ENNReal.ofReal (lpFactor B r * |t|^(-δ/(2*r))) := by
  have ht' := abs_pos.mpr ht
  have he := dyadic_bound hr (by positivity : 0 < |t|^(δ/2)) hB w hb
  have h₀ : ⇑(𝓕 w : Signal) =ᵐ[volume] fun x => ((f-T) x : ℂ) := hw
  rw [real_norm h₀,lpFactor,show -δ/(2*r) = δ/2 * -r⁻¹ by ring,Real.rpow_mul ht'.le]
  exact he

def Tests (q : Matrix (Fin d) (Fin d) ℂ) (T : ℝ → ℝ) (δ r C : ℝ) : Prop :=
  ∀ t : ℝ, t ≠ 0 → ∀ f g : ℝ → ℝ, MemLp g (ENNReal.ofReal r.conjExponent) volume →
    (∀ z : ℝ, (∫ x in (0:ℝ)..z, g x) = f z - f 0) →
    Summable (fun m : ℤ => ct q t m * f (m / |t|^(2/3:ℝ))) ∧
    |(∑' m : ℤ, ct q t m * f (m / |t|^(2/3:ℝ))) - f 0 - ∫ x, T x * g x| ≤
      C * |t|^(-δ/(2*r)) * (eLpNorm g (ENNReal.ofReal r.conjExponent) volume).toReal

lemma tests_of_lp (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (hr : 2 ≤ r) {C : ℝ} (hC : 0 < C)
    (he : ∀ t : ℝ, t ≠ 0 → eLpNorm (finite q t - T) (ENNReal.ofReal r) volume ≤
      ENNReal.ofReal (C * |t|^(-δ/(2*r)))) :
    Tests q T δ r C := by
  intro t ht' f g hg hf
  exact discrete_test_error (charge_mass hH h0 ht t) (charge_first ht t) _
    (Real.HolderConjugate.conjExponent (by linarith : 1 < r)) hg hf
    (T := T) (by positivity) (he t ht')

end Kpz.Profile.Step
