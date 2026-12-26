import Kpz.ThermalTransport.Asymmetry
import Kpz.ThermalPressure.IntervalEnergy
import Kpz.ThermalCells.CurrentTail
import Kpz.Transport.BondFourier

/-!
# The variance of the integrated current at a fixed momentum

The mean of `1 - cos tω` over a short interval of momenta bounds the variance
of the integrated current at one point of the interval, because the variance
is a Lipschitz function of the momentum with a constant that is polynomial in
the time. The interval is placed next to the given momentum and away from
zero, so that the lattice momentum is comparable over the whole interval.
-/

noncomputable section

open Real Filter MeasureTheory Set Kpz.Profile Kpz.Profile.Cut Kpz.Setting
open scoped Topology BigOperators ComplexConjugate InnerProductSpace ENNReal NNReal

namespace Kpz.ThermalPressure.Joint

open ThermalTransport Kernel

lemma chord_Dk (k : ℝ) : ‖1 - Complex.exp (-(Complex.I * k))‖ = Dk k := by
  have h₁ : ‖1 - Complex.exp (-(Complex.I * k))‖^2 = Dk k^2 := by
    rw [Dk_sq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    have h₂ : -(Complex.I * (k:ℂ)) = ((-k:ℝ):ℂ)*Complex.I := by push_cast; ring
    rw [h₂,Complex.sub_re,Complex.sub_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
      Complex.one_re,Complex.one_im,Real.cos_neg,Real.sin_neg]
    nlinarith [Real.sin_sq_add_cos_sq k]
  exact (pow_left_inj₀ (norm_nonneg _) (Dk_nonneg k) two_ne_zero).mp h₁

lemma chordSup_le {k₀ ℓ : ℝ} (hℓ : 0 ≤ ℓ) : chordSup k₀ ℓ ≤ |k₀|+ℓ/2 := by
  have : Nonempty (Icc (k₀ - ℓ/2) (k₀ + ℓ/2)) := ⟨⟨k₀,by constructor <;> linarith⟩⟩
  refine ciSup_le fun k => ?_
  rw [chord_Dk]
  refine (Dk_le_abs _).trans ?_
  have h₁ : |(k:ℝ) - k₀| ≤ ℓ/2 := abs_le.mpr ⟨by linarith [k.2.1],by linarith [k.2.2]⟩
  calc |(k:ℝ)| = |k₀ + (k-k₀)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- An interval next to a given momentum, at a distance from zero that exceeds its length. -/
lemma near_centre {k ℓ : ℝ} (hk : |k| ≤ π) (hℓ : 0 < ℓ) (h₁ : ℓ ≤ 1/4) :
    ∃ k₀ : ℝ, |k₀-k| ≤ 2*ℓ ∧ 2*ℓ ≤ |k₀| ∧ |k₀| ≤ π - ℓ := by
  have hπ := pi_gt_three
  rcases le_total 0 k with hs | hs
  · rw [abs_of_nonneg hs] at hk
    rcases le_total k 1 with hk₁ | hk₁
    · refine ⟨k+2*ℓ,?_,?_,?_⟩
      · rw [show k+2*ℓ-k = 2*ℓ by ring,abs_of_nonneg (by positivity)]
      · rw [abs_of_nonneg (by positivity)]; linarith
      · rw [abs_of_nonneg (by positivity)]; linarith
    · refine ⟨k-2*ℓ,?_,?_,?_⟩
      · rw [show k-2*ℓ-k = -(2*ℓ) by ring,abs_neg,abs_of_nonneg (by positivity)]
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonpos hs] at hk
    rcases le_total (-1) k with hk₁ | hk₁
    · refine ⟨k-2*ℓ,?_,?_,?_⟩
      · rw [show k-2*ℓ-k = -(2*ℓ) by ring,abs_neg,abs_of_nonneg (by positivity)]
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith)]; linarith
    · refine ⟨k+2*ℓ,?_,?_,?_⟩
      · rw [show k+2*ℓ-k = 2*ℓ by ring,abs_of_nonneg (by positivity)]
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith)]; linarith

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type*} {R : ι → H →L[ℂ] H} {E : Equilibrium H}
  {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} [MeasurableSpace X] [BorelSpace X]

/-- The change of the momentum density in terms of the variance. -/
lemma density_variance (Q : Charge E) (k t : ℝ) :
    (E.phi Q.q Q.q k 0).re - (E.phi Q.q Q.q k t).re =
      Q.correlation.χ*(Dk k^2/2*Q.spectrum.variance k t) := by
  have hχ := Q.correlation.χ_pos
  have h (s : ℝ) : (E.phi Q.q Q.q k s).re =
      Q.correlation.χ*∫ ω : ℝ, Real.cos (ω*s) ∂Q.spectrum.S k := by
    have h₁ := Q.spectral_spin k s
    have h₂ : (charFun (Q.spectrum.S k) s).re = ∫ ω : ℝ, Real.cos (ω*s) ∂Q.spectrum.S k := by
      rw [charFun_apply_real]
      have h₃ : Integrable (fun ω : ℝ => Complex.exp (s*ω*Complex.I)) (Q.spectrum.S k) :=
        (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun ω => by
          rw [show (s:ℂ)*ω*Complex.I = ((s*ω:ℝ):ℂ)*Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I])
      refine Eq.trans (integral_re h₃).symm (integral_congr_ae (ae_of_all _ fun ω => ?_))
      change (Complex.exp (s*ω*Complex.I)).re = _
      rw [show (s:ℂ)*ω*Complex.I = ((s*ω:ℝ):ℂ)*Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re,mul_comm]
    rw [← h₂,h₁,Complex.div_ofReal_re]
    field_simp
  rw [← Spectrum.departure_variance]
  unfold Spectrum.departure
  rw [integral_sub (integrable_const _) (Q.spectrum.integrable_cos k t),h 0,h t]
  simp only [mul_zero,Real.cos_zero]
  ring

/-- A bound for the mean of `1 - cos tω` on short intervals gives a bound for the variance at a
fixed momentum. -/
theorem variance_interval (Q : Charge E) (A : Model E R ρ) {C : ℝ} {p : ℕ} (hC : 0 ≤ C)
    (hj : E.Tempered Q.j C p) {K Y Z t ℓ k : ℝ} (ht : 0 ≤ t) (hk : |k| ≤ π) (hℓ : 0 < ℓ)
    (h₁ : ℓ ≤ 1/4) (hK : 0 ≤ K) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (h : ∀ k₀, ∫ x in A.interval k₀ ℓ, (1 - (A.time t x).re) ∂cyclicLaw ρ Q.q ≤
      K*ℓ*(chordSup k₀ ℓ^2*Y + Z)) :
    Q.spectrum.variance k t ≤ 3*ℓ*(2*C/Q.correlation.χ*(1+t)^(p+2)) +
      6*π^3*K/Q.correlation.χ*(Y+Z/ℓ^2) := by
  have hχ := Q.correlation.χ_pos
  obtain ⟨k₀,h₂,h₃,h₄⟩ := near_centre hk hℓ h₁
  obtain ⟨V,hV⟩ : ∃ V, V = Q.spectrum.variance k t - 3*ℓ*(2*C/Q.correlation.χ*(1+t)^(p+2)) :=
    ⟨_,rfl⟩
  have hrhs : 0 ≤ 6*π^3*K/Q.correlation.χ*(Y+Z/ℓ^2) := by positivity
  suffices V ≤ 6*π^3*K/Q.correlation.χ*(Y+Z/ℓ^2) by rw [hV] at this; linarith
  by_cases hV₀ : V ≤ 0
  · linarith
  push Not at hV₀
  have hπ := pi_pos
  have hk₀ : 0 < |k₀| := by linarith
  have hnear (l : ℝ) (hl : |l-k₀| ≤ ℓ/2) : 9/(4*π^2)*|k₀|^2 ≤ Dk l^2 ∧
      V ≤ Q.spectrum.variance l t := by
    have h₅ : |l| ≤ |k₀|+ℓ/2 := by
      calc |l| = |k₀ + (l-k₀)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by linarith)
    have h₆ : 3/4*|k₀| ≤ |l| := by
      have : |k₀| ≤ |l| + ℓ/2 := by
        calc |k₀| = |l + -(l-k₀)| := by congr 1; ring
          _ ≤ |l| + |-(l-k₀)| := abs_add_le _ _
          _ ≤ _ := by rw [abs_neg]; linarith
      linarith
    constructor
    · have h₇ := Kpz.Transport.Dk_ge_abs_jordan (k := l) (by linarith)
      have h₈ : 3/(2*π)*|k₀| ≤ Dk l := by
        refine le_trans ?_ h₇
        calc 3/(2*π)*|k₀| = 2/π*(3/4*|k₀|) := by field_simp; ring
          _ ≤ _ := by gcongr
      calc 9/(4*π^2)*|k₀|^2 = (3/(2*π)*|k₀|)^2 := by field_simp; ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) h₈ 2
    · have h₇ := Q.variance_lipschitz hC hj k l ht
      have h₈ : |k-l| ≤ 3*ℓ := by
        calc |k-l| = |-(k₀-k) + -(l-k₀)| := by congr 1; ring
          _ ≤ |-(k₀-k)| + |-(l-k₀)| := abs_add_le _ _
          _ ≤ _ := by rw [abs_neg,abs_neg]; linarith
      have h₉ := (le_abs_self _).trans (h₇.trans (mul_le_mul_of_nonneg_right h₈ (by positivity)))
      rw [hV]; linarith
  have h₅ := A.interval_mean Q.spin (k₀ := k₀) (h := ℓ/2) (by positivity) (by linarith [pi_gt_three])
    (t := t) (b := Q.correlation.χ*(9/(4*π^2)*|k₀|^2/2*V)) (fun l hl => by
      rw [density_variance]
      obtain ⟨h₆,h₇⟩ := hnear l hl
      gcongr)
  rw [show 2*(ℓ/2) = ℓ by ring] at h₅
  have h₆ := h₅.trans (mul_le_mul_of_nonneg_left (h k₀) (by positivity))
  have h₇ : chordSup k₀ ℓ^2 ≤ 25/16*|k₀|^2 := by
    have h₈ : 0 ≤ chordSup k₀ ℓ := by
      have := (add_nonneg (norm_nonneg (k₀ : AddCircle (2*π))) hℓ.le).trans
        (chordSup_ge k₀ hℓ (by linarith))
      exact nonneg_of_mul_nonneg_right this (by positivity)
    calc _ ≤ (5/4*|k₀|)^2 := pow_le_pow_left₀ h₈ ((chordSup_le hℓ.le).trans (by linarith)) 2
      _ = _ := by ring
  have h₈ : Z ≤ |k₀|^2*(Z/ℓ^2) := by
    have h₉ : ℓ^2 ≤ |k₀|^2 := pow_le_pow_left₀ hℓ.le (by linarith) 2
    calc Z = ℓ^2*(Z/ℓ^2) := by field_simp
      _ ≤ _ := by gcongr
  have h₉ : chordSup k₀ ℓ^2*Y + Z ≤ 25/16*(|k₀|^2*(Y+Z/ℓ^2)) := by
    have := mul_le_mul_of_nonneg_right h₇ hY
    have : 0 ≤ |k₀|^2*(Z/ℓ^2) := by positivity
    nlinarith
  have h₁₀ := h₆.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₉
    (by positivity : 0 ≤ K*ℓ)) (by positivity : 0 ≤ 2*π))
  have h₁₁ : (|k₀|^2*ℓ)*(9*Q.correlation.χ*V) ≤ (|k₀|^2*ℓ)*(50*π^3*K*(Y+Z/ℓ^2)) := by
    have h₁₂ := mul_le_mul_of_nonneg_left h₁₀ (by positivity : 0 ≤ 16*π^2)
    calc _ = 16*π^2*(Q.correlation.χ*(9/(4*π^2)*|k₀|^2/2*V)*(ℓ/2)) := by field_simp; ring
      _ ≤ _ := h₁₂
      _ = _ := by ring
  have h₁₂ := le_of_mul_le_mul_left h₁₁ (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ hχ]
  have : 0 ≤ π^3*K*(Y+Z/ℓ^2) := by positivity
  linarith

/-- The variance is periodic in the momentum. -/
lemma variance_periodic (Q : Charge E) (t : ℝ) (k : ℝ) (j : ℤ) :
    Q.spectrum.variance (k + j*(2*π)) t = Q.spectrum.variance k t := by
  simp only [Q.variance_phi,E.phi_periodic]

/-- Every momentum is equal to one in `[-π,π]` up to a multiple of `2π`. -/
lemma exists_shift (l : ℝ) : ∃ j : ℤ, |l + j*(2*π)| ≤ π := by
  have hp : (0:ℝ) < 2*π := by positivity
  refine ⟨-round (l/(2*π)),?_⟩
  have h₁ := abs_sub_round (l/(2*π))
  have h₂ : l + ((-round (l/(2*π)) : ℤ):ℝ)*(2*π) = (l/(2*π) - round (l/(2*π)))*(2*π) := by
    push_cast; field_simp; ring
  rw [h₂,abs_mul,abs_of_pos hp]
  calc _ ≤ 1/2*(2*π) := by gcongr
    _ = _ := by ring

end Kpz.ThermalPressure.Joint
