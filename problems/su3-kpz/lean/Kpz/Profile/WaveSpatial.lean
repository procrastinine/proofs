import Kpz.Profile.WaveIncrement
import Kpz.Profile.WaveCompact

/-!
# Decay of the integrated profile

The second difference at separation h is small in L¹. On the central
interval the logarithmic modulus suffices. Outside the interval we use the
4/3 power furnished by the temporal characteristic function. In the Fourier
integral a separation of half a wavelength gives a factor of four.
-/
noncomputable section
open Real Matrix MeasureTheory Filter Set
open scoped Topology
namespace Kpz.Profile

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}
variable {B L p x h : ℝ}

/-- Twice the inverse Fourier transform of the limiting current quotient. -/
def gamma (G : ℝ → ℝ) (x : ℝ) := 2 * inverseWave G x

lemma gamma_eq (G : ℝ → ℝ) (x : ℝ) : gamma G x = (∫ p, cos (x*p) * G p) / π := by
  unfold gamma inverseWave
  ring

lemma gamma_even (G : ℝ → ℝ) : Function.Even (gamma G) := by
  intro x
  simp only [gamma_eq,neg_mul,cos_neg]

def secondIncrement (G : ℝ → ℝ) (h p : ℝ) := G (p+h)+G (p-h)-2*G p

lemma secondIncrement_integrable (hi : Integrable G) (h : ℝ) :
    Integrable (secondIncrement G h) :=
  ((hi.comp_add_right h).add (hi.comp_sub_right h)).sub (hi.const_mul 2)

lemma secondIncrement_even (he : Function.Even G) (h : ℝ) :
    Function.Even (secondIncrement G h) := by
  intro p
  rw [secondIncrement,secondIncrement,show -p+h = -(p-h) by ring,show -p-h = -(p+h) by ring,
    he,he,he,add_comm]

private lemma secondIncrement_central (hi : Integrable G) (hh : 0 < h) (hu : h ≤ 1)
    (hL : ∀ p y, |p-y| ≤ 1 → |G p-G y| ≤ L*|p-y| * (1+log |p-y|⁻¹)^11) :
    (∫ p in Ioc 0 (h^(1/4:ℝ)), |secondIncrement G h p|) ≤
      2*L*h^(5/4:ℝ)*(1+log h⁻¹)^11 := by
  let D := L*h*(1+log h⁻¹)^11
  have h₁ (p : ℝ) : |G (p+h)-G p| ≤ D := by
    have he : |p+h-p| = h := by rw [add_sub_cancel_left,abs_of_pos hh]
    simpa only [he,D] using hL (p+h) p (he.trans_le hu)
  have h₂ (p : ℝ) : |G (p-h)-G p| ≤ D := by
    have he : |p-h-p| = h := by rw [show p-h-p = -h by ring,abs_neg,abs_of_pos hh]
    simpa only [he,D] using hL (p-h) p (he.trans_le hu)
  calc
    _ ≤ ∫ _ : ℝ in Ioc 0 (h^(1/4:ℝ)), D+D := by
      refine setIntegral_mono_on (secondIncrement_integrable hi h).abs.integrableOn
        (integrableOn_const (by simp)) measurableSet_Ioc ?_
      intro p _
      rw [secondIncrement,show G (p+h)+G (p-h)-2*G p =
        (G (p+h)-G p)+(G (p-h)-G p) by ring]
      exact (abs_add_le _ _).trans (add_le_add (h₁ p) (h₂ p))
    _ = _ := by
      rw [setIntegral_const,volume_real_Ioc,sub_zero,max_eq_left (by positivity),smul_eq_mul,
        show h^(5/4:ℝ) = h^(1/4:ℝ)*h by rw [← Real.rpow_add_one hh.ne']; norm_num]
      unfold D
      ring

private lemma secondIncrement_outer (hi : Integrable G) (hh : 0 < h) (hu : h ≤ 1)
    (hs : ∀ p, h ≤ p → |secondIncrement G h p| ≤ 128*B*(h/p)^(4/3:ℝ)) :
    (∫ p in Ioi (h^(1/4:ℝ)), |secondIncrement G h p|) ≤
      384*B*h^(5/4:ℝ) := by
  have ha : 0 < h^(1/4:ℝ) := by positivity
  have hb : h ≤ h^(1/4:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hh hu
      (by norm_num : (1/4:ℝ) ≤ 1)
  have he := integrableOn_Ioi_rpow_of_lt (by norm_num : (-4/3:ℝ) < -1) ha
  calc
    _ ≤ ∫ p in Ioi (h^(1/4:ℝ)), 128*B*h^(4/3:ℝ)*p^(-4/3:ℝ) := by
      refine setIntegral_mono_on (secondIncrement_integrable hi h).abs.integrableOn
        (he.const_mul _) measurableSet_Ioi fun p hp => ?_
      have hp' := ha.trans hp
      refine (hs p (hb.trans hp.le)).trans_eq ?_
      rw [Real.div_rpow hh.le hp'.le,neg_div,Real.rpow_neg hp'.le]
      ring
    _ = _ := by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) ha,
        ← Real.rpow_mul hh.le,
        show h^(5/4:ℝ) = h^(4/3:ℝ)*h^((1/4:ℝ)*(-4/3+1)) by
          rw [← Real.rpow_add hh]; norm_num]
      ring

theorem StrongLimit.secondIncrement_L1 (hg : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) (hB : 0 ≤ B) (hG : ∀ p, G p ≤ B)
    (hL : ∀ p y, |p-y| ≤ 1 → |G p-G y| ≤ L*|p-y| * (1+log |p-y|⁻¹)^11)
    (hh : 0 < h) (hu : h ≤ 1) :
    (∫ p, |secondIncrement G h p|) ≤ (4*L+768*B)*h^(5/4:ℝ)*(1+log h⁻¹)^11 := by
  have hi := hg.integrable hd hH h0 htr
  have hdif := (secondIncrement_integrable hi h).abs
  have he := secondIncrement_even (hg.even hd hH h0 htr) h
  have hf : (fun p => |secondIncrement G h p|) = fun p => |secondIncrement G h (|p|)| := by
    funext p
    rcases le_total 0 p with hp|hp
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hp,he]
  have ha : 0 ≤ h^(1/4:ℝ) := by positivity
  rw [hf,integral_comp_abs (f := fun p => |secondIncrement G h p|),
    ← Ioc_union_Ioi_eq_Ioi ha,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      hdif.integrableOn hdif.integrableOn]
  have hc := secondIncrement_central hi hh hu hL
  have ho := secondIncrement_outer hi hh hu (B := B)
    (fun p hp => hg.second_increment hd hH h0 htr hB hG hh hp)
  have hl := Real.log_nonneg ((one_le_inv₀ hh).mpr hu)
  have hl' : 1 ≤ (1+log h⁻¹)^11 := one_le_pow₀ (by linarith)
  have hle := le_mul_of_one_le_right (by positivity : 0 ≤ 384*B*h^(5/4:ℝ)) hl'
  linarith only [hc,ho,hle]

lemma gamma_spectrum (hi : Integrable G) (he : Function.Even G) (ξ : ℝ) :
    spectrum G ξ = ((π * gamma G (2*π*ξ) : ℝ) : ℂ) := by
  rw [spectrum_even hi he,gamma_eq,mul_div_cancel₀ _ pi_pos.ne']

lemma gamma_continuous (hi : Integrable G) (he : Function.Even G) :
    Continuous (gamma G) := by
  have hs : Continuous (spectrum G) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (hi.ofReal (𝕜 := ℂ))
  have h : gamma G = fun x => (spectrum G (x/(2*π))).re/π := by
    funext x
    rw [gamma_spectrum hi he, Complex.ofReal_re,
       mul_div_cancel₀ _ (by positivity : (2:ℝ)*π ≠ 0), mul_div_cancel_left₀ _ pi_pos.ne']
  rw [h]
  fun_prop

lemma gamma_bound (hi : Integrable G) (x : ℝ) :
    |gamma G x| ≤ (∫ p, |G p|) / π := by
  rw [gamma_eq,abs_div,abs_of_pos pi_pos,← Real.norm_eq_abs]
  apply div_le_div_of_nonneg_right _ pi_pos.le
  refine norm_integral_le_of_norm_le hi.abs (.of_forall fun p => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)

private lemma shifted_cosine_integral (hi : Integrable G) (hx : x*h = π) :
    (∫ p, cos (x*p) * secondIncrement G h p) = -4*π*gamma G x := by
  let f := fun p : ℝ => cos (x*p)*G p
  have hf : Integrable f := hi.bdd_mul (c := 1) (by fun_prop)
    (.of_forall fun p => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  have he : (fun p => cos (x*p)*secondIncrement G h p) =
      fun p => -(f (p+h) + f (p-h)) - 2*f p := by
    funext p
    dsimp [secondIncrement,f]
    rw [mul_add x p h,mul_sub x p h,hx,cos_add_pi,cos_sub_pi]
    ring
  have ha : Integrable (fun p => f (p+h)+f (p-h)) :=
    (hf.comp_add_right h).add (hf.comp_sub_right h)
  have hb : Integrable (fun p => -(f (p+h)+f (p-h))) := ha.neg
  rw [he,integral_sub hb (hf.const_mul _),integral_neg,integral_const_mul,
    integral_add (hf.comp_add_right h) (hf.comp_sub_right h),
    integral_add_right_eq_self, integral_sub_right_eq_self, gamma_eq]
  change -((∫ p, f p)+(∫ p, f p))-2*(∫ p, f p) = -4*π*((∫ p, f p)/π)
  field_simp
  ring

/-- A shift by half a wavelength transfers the second difference estimate
to the inverse transform. -/
lemma gamma_increment_bound (hi : Integrable G) (hx : x*h = π) :
    4*π*|gamma G x| ≤ ∫ p, |secondIncrement G h p| := by
  have he := congrArg abs (shifted_cosine_integral hi hx)
  rw [abs_mul,neg_mul,abs_neg,abs_of_pos (by positivity : (0:ℝ)<4*π)] at he
  rw [← he,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (secondIncrement_integrable hi h).abs (.of_forall fun p => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)

theorem StrongLimit.gamma_cutoff (hg : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) (hB : 0 ≤ B) (hG : ∀ p, G p ≤ B)
    (hL : ∀ p y, |p-y| ≤ 1 → |G p-G y| ≤ L*|p-y| * (1+log |p-y|⁻¹)^11)
    (hx : π ≤ x) :
    4*π*|gamma G x| ≤ (4*L+768*B)*(π/x)^(5/4:ℝ)*(1+log (π/x)⁻¹)^11 := by
  have hx' := pi_pos.trans_le hx
  exact (gamma_increment_bound (hg.integrable hd hH h0 htr) (h := π/x)
    (mul_div_cancel₀ π hx'.ne')).trans
      (hg.secondIncrement_L1 hd hH h0 htr hB hG hL (by positivity) ((div_le_one hx').mpr hx))

end Kpz.Profile
