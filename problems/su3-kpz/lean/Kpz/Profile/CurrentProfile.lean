import Kpz.Profile.ScatterOpticalInterval
import Kpz.Profile.ScatterOpticalModulus
import Kpz.Profile.ScatterOpticalWave
import Kpz.Profile.ScatterOpticalTranslate
import Kpz.Profile.WaveFrequencyBounds

/-!
# Current spectra whose transforms have a profile

Consider a family of current spectra, one for each momentum. Rescale the frequency by `v` and the
momentum by `v^(2/3)`. If the transforms of the rescaled spectra are given by a profile `G` up to a
power of `v`, then the mass of a frequency interval has the exponent two thirds, with a coefficient
that is determined by `G 0`. The Ward identity gives the tail of the charge spectrum. These
statements use only the measures, and they apply to the trace state as well as to a thermal state.
-/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile.Optical
open Kpz.ZeroMomentum Kpz.Transport

variable {I : ℝ → Measure ℝ} {G : ℝ → ℝ} {δ B : ℝ}

/-- On the scale `v` of the frequency and `v^(2/3)` of the momentum, the transforms of the current
spectra `I` have the profile `G`. The error is a power of `v`, for all times. -/
structure CurrentProfile (I : ℝ → Measure ℝ) (G : ℝ → ℝ) (δ B : ℝ) : Prop where
  delta_pos : 0 < δ
  delta_le : δ ≤ 1/2
  const_pos : 0 < B
  transform : ∀ k v : ℝ, 0 < v → |k| ≤ Real.pi → ∀ t : ℝ,
    |(∫ x, kernT t x ∂rescaled (I k) v) - 2*|t|^(4/3:ℝ)*G (k/v^(2/3:ℝ)*|t|^(2/3:ℝ))| ≤
      B*v^δ*|t|^((4/3:ℝ)-δ)

/-- The family with the rate given in terms of the variance at the times `N³`. -/
lemma CurrentProfile.of_variance {η K A M N₀ : ℝ} (hη : 0 < η) (hK : 0 < K) (hA : 0 ≤ A)
    (hM : 0 ≤ M) (hN₀ : 1 ≤ N₀) (hG : ∀ p, |G p| ≤ A)
    (hs : ∀ k t, |∫ w, kernT t w ∂I k| ≤ M*t^2)
    (h : ∀ N : ℝ, N₀ ≤ N → ∀ p, |p| ≤ Real.pi*N^2 →
      |(∫ w, kernT (N^3) w ∂I (p/N^2))/(2*N^4) - G p| ≤ K*N^(-η)) :
    CurrentProfile I G (min (η/3) (1/2)) (2*(K + (N₀^2*M+A)*N₀^(3*min (η/3) (1/2)))) := by
  obtain ⟨δ,hδ⟩ : ∃ δ, δ = min (η/3) (1/2) := ⟨_,rfl⟩
  have hδ₀ : 0 < δ := by rw [hδ]; positivity
  have hδ₁ : 3*δ ≤ η := by linarith [show δ ≤ η/3 by rw [hδ]; exact min_le_left _ _]
  have hδ₂ : δ ≤ 1/2 := by rw [hδ]; exact min_le_right _ _
  rw [← hδ]
  have hN' : 0 < N₀ := by linarith
  obtain ⟨C,hC⟩ : ∃ C, C = K + (N₀^2*M+A)*N₀^(3*δ) := ⟨_,rfl⟩
  have hC₀ : 0 < C := by rw [hC]; positivity
  rw [← hC]
  have hfull (N : ℝ) (hN : 0 < N) (p : ℝ) (hp : |p| ≤ Real.pi*N^2) :
      |(∫ w, kernT (N^3) w ∂I (p/N^2))/(2*N^4) - G p| ≤ C*N^(-(3*δ)) := by
    rcases le_total N₀ N with hn | hn
    · refine (h N hn p hp).trans (mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le (hN₀.trans hn)
        (neg_le_neg hδ₁)) (by positivity) hC₀.le)
      rw [hC]; exact le_add_of_nonneg_right (by positivity)
    · have h₁ : |(∫ w, kernT (N^3) w ∂I (p/N^2))/(2*N^4) - G p| ≤ N₀^2*M+A := by
        refine (abs_sub _ _).trans (add_le_add ?_ (hG p))
        rw [abs_div,abs_of_pos (by positivity : 0 < 2*N^4),div_le_iff₀ (by positivity)]
        have h₂ : N^2 ≤ N₀^2 := pow_le_pow_left₀ hN.le hn 2
        have h₃ : 0 ≤ N^4*(M*N₀^2) := by positivity
        calc _ ≤ M*(N^3)^2 := hs _ _
          _ = N^4*(M*N^2) := by ring
          _ ≤ N^4*(M*N₀^2) := by gcongr
          _ ≤ _ := by linarith
      refine h₁.trans ?_
      rw [Real.rpow_neg hN.le,← div_eq_mul_inv,le_div_iff₀ (by positivity),hC]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN.le hn (by positivity))
        (by positivity)).trans (le_add_of_nonneg_left hK.le)
  refine ⟨hδ₀,hδ₂,by positivity,fun k v hv hk t => ?_⟩
  by_cases ht : t = 0
  · rw [ht,zero_kernel,abs_zero,Real.zero_rpow (by norm_num : (4/3:ℝ) ≠ 0),mul_zero,zero_mul,
      sub_zero,abs_zero]
    positivity
  have hu := abs_pos.mpr ht
  have hs' : 0 < |t|/v := by positivity
  obtain ⟨N,hN⟩ : ∃ N, N = (|t|/v)^(1/3:ℝ) := ⟨_,rfl⟩
  have hNp : 0 < N := by rw [hN]; positivity
  have hp : k/v^(2/3:ℝ)*|t|^(2/3:ℝ) = k*N^2 := by
    rw [hN,scale_square hs',Real.div_rpow hu.le hv.le]
    ring
  have h₁ := hfull N hNp (k*N^2) (by
    rw [abs_mul,abs_of_nonneg (sq_nonneg N)]
    exact mul_le_mul_of_nonneg_right hk (sq_nonneg _))
  rw [mul_div_cancel_right₀ _ (by positivity : N^2 ≠ 0)] at h₁
  have h₂ : N^3 = |t|/v := by rw [hN]; exact scale_cube hs'
  have h₃ : N^4 = |t|^(4/3:ℝ)/v^(4/3:ℝ) := by
    rw [hN,scale_fourth hs',Real.div_rpow hu.le hv.le]
  have h₄ : N^(-(3*δ)) = v^δ*|t|^(-δ) := by
    rw [hN,scale_rate hs',show 3*δ/3 = δ by ring,Real.div_rpow hu.le hv.le,Real.rpow_neg hv.le,
      div_inv_eq_mul,mul_comm]
  have h₅ : (∫ x, kernT t x ∂rescaled (I k) v) =
      2*|t|^(4/3:ℝ)*((∫ w, kernT (N^3) w ∂I k)/(2*N^4)) := by
    rw [scaled_kernel hv,h₂,h₃]
    field_simp
  rw [h₅,hp,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2*|t|^(4/3:ℝ))]
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans (le_of_eq ?_)
  rw [h₄,sub_eq_add_neg,Real.rpow_add hu]
  ring

namespace CurrentProfile

/-- **The mass of a frequency interval has the exponent two thirds**, uniformly in the momentum and
without a logarithm. -/
theorem upper [∀ k, IsFiniteMeasure (I k)] (h : CurrentProfile I G δ B) {A M : ℝ}
    (hG : ∀ p, |G p| ≤ A) (hM : ∀ k, (I k).real univ ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ k v : ℝ, 0 < v → |k| ≤ Real.pi →
      v^(-2/3:ℝ)*(I k).real (Icc (-v) v) ≤ C := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (hG 0)
  have hM₀ : 0 ≤ M := measureReal_nonneg.trans (hM 0)
  have hB := h.const_pos
  refine ⟨2*(2*A+B)+M,by positivity,fun k v hv hk => ?_⟩
  rcases le_total v 1 with hv₁ | hv₁
  · have h₁ := h.transform k v hv hk 1
    rw [abs_one,Real.one_rpow,Real.one_rpow,Real.one_rpow,mul_one,mul_one,mul_one] at h₁
    have h₂ : (∫ x, kernT (1:ℝ)⁻¹ x ∂rescaled (I k) v) ≤ 2*A+B := by
      rw [inv_one]
      have h₃ := (abs_le.mp h₁).2
      have h₄ := (abs_le.mp (hG (k/v^(2/3:ℝ)))).2
      have h₅ : B*v^δ ≤ B :=
        mul_le_of_le_one_right hB.le (Real.rpow_le_one hv.le hv₁ h.delta_pos.le)
      linarith
    have h₃ := (measure_bound one_pos (finite_kernel _) h₂).2
    rw [rescaled_interval hv,one_mul,one_pow,mul_one] at h₃
    linarith
  · have h₁ : v^(-2/3:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hv₁ (by norm_num)
    have h₂ : (I k).real (Icc (-v) v) ≤ M := (measureReal_mono (subset_univ _)).trans (hM k)
    calc _ ≤ 1*M := mul_le_mul h₁ h₂ measureReal_nonneg zero_le_one
      _ ≤ _ := by linarith

private lemma sixteenth {x : ℝ} (hx : 0 ≤ x) (δ : ℝ) : (x^(δ/16))^16 = x^δ := by
  rw [← Real.rpow_mul_natCast hx]
  congr 1
  push_cast
  ring

/-- **The coefficient of the mass of a frequency interval.** At a momentum where the bound `C` of the
exponent two thirds is known, the error is small when the frequency is small and the momentum is
small on the scale `v^(2/3)`. -/
theorem interval [∀ k, IsFiniteMeasure (I k)] (h : CurrentProfile I G δ B) {C L : ℝ}
    (hg : 0 < G 0) (hL : 0 ≤ L) (hl : ∀ p y : ℝ, |G p-G y| ≤ L*|p-y|^δ) (hC : 0 < C) :
    ∃ D η : ℝ, 0 < D ∧ 0 < η ∧ η ≤ 1/3 ∧ ∀ k : ℝ,
      (∀ v : ℝ, 0 < v → v^(-2/3:ℝ)*(I k).real (Icc (-v) v) ≤ C) → ∀ v : ℝ, 0 < v →
      |v^(-2/3:ℝ)*(I k).real (Icc (-v) v) - 3*coefficient G| ≤
        D*(v^η + (|k|/v^(2/3:ℝ))^η) := by
  have hδ := h.delta_pos
  have hδ' := h.delta_le
  have hB := h.const_pos
  have hc := coefficient_pos hg
  have hT := tentConstant_pos
  obtain ⟨E,hE⟩ : ∃ E, E = 2*C+6*coefficient G+2*tentConstant*(4*G 0+3*(B+2*L)) := ⟨_,rfl⟩
  have hE₀ : 0 < E := by rw [hE]; positivity
  refine ⟨E+(C+3*coefficient G),δ/16,by positivity,by positivity,by linarith,
    fun k hu v hv => ?_⟩
  obtain ⟨r,hr⟩ : ∃ r, r = |k|/v^(2/3:ℝ) := ⟨_,rfl⟩
  have hr₀ : 0 ≤ r := by rw [hr]; positivity
  rw [← hr]
  obtain ⟨a,ha⟩ : ∃ a, a = v^(δ/16)+r^(δ/16) := ⟨_,rfl⟩
  have ha₀ : 0 < a := by rw [ha]; positivity
  rw [← ha]
  by_cases hs : v ≤ 1 ∧ r ≤ 1
  · have hk : |k| ≤ Real.pi := by
      have h₁ : |k| = r*v^(2/3:ℝ) := by rw [hr]; field_simp
      have h₂ : v^(2/3:ℝ) ≤ 1 := Real.rpow_le_one hv.le hs.1 (by norm_num)
      have h₃ : r*v^(2/3:ℝ) ≤ 1*1 := mul_le_mul hs.2 h₂ (by positivity) zero_le_one
      linarith [Real.pi_gt_three]
    have hva : v^δ ≤ a^16 := by
      rw [← sixteenth hv.le,ha]
      exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) 16
    have hka : r^δ ≤ a^16 := by
      rw [← sixteenth hr₀,ha]
      exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (by positivity)) 16
    have h₁ : |(rescaled (I k) v).real (Icc (-1) 1) - 3*coefficient G| ≤ E*a := by
      rw [hE]
      refine unit_interval ha₀ hg ?_ (by positivity : 0 ≤ B+2*L) (fun t => ?_)
      · rw [rescaled_interval hv,one_mul]; exact hu v hv
      have he := (h.transform k v hv hk t).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hva hB.le)
          (rpow_quadratic (by linarith) (by linarith) t) (by positivity) (by positivity))
      have hy := holder_time hL hδ.le (by linarith) hl (k/v^(2/3:ℝ)) 0 t
      rw [zero_mul,sub_zero,abs_div,abs_of_nonneg (Real.rpow_nonneg hv.le _),
        mul_right_comm (2:ℝ) _ (G 0),← hr] at hy
      have hz := hy.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hka
        (by positivity : 0 ≤ 2*L)) (by positivity))
      exact (abs_sub_le _ _ _).trans ((add_le_add he hz).trans_eq (by ring))
    rw [rescaled_interval hv,one_mul] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right (by linarith) ha₀.le)
  · have h₁ : 1 ≤ a := by
      rw [ha]
      by_cases hv₁ : v ≤ 1
      · have hr₁ : 1 ≤ r := le_of_not_ge fun h₁ => hs ⟨hv₁,h₁⟩
        exact (Real.one_le_rpow hr₁ (by positivity)).trans
          (le_add_of_nonneg_left (by positivity))
      · exact (Real.one_le_rpow (le_of_not_ge hv₁) (by positivity)).trans
          (le_add_of_nonneg_right (by positivity))
    refine (abs_sub _ _).trans (le_trans ?_ (le_mul_of_one_le_right (by positivity) h₁))
    rw [abs_of_nonneg (by positivity : 0 ≤ v^(-2/3:ℝ)*(I k).real (Icc (-v) v)),
      abs_of_pos (by positivity : 0 < 3*coefficient G)]
    linarith [hu v hv]

end CurrentProfile

/-- The tail of a charge spectrum follows from the mass of the frequency intervals of the current
spectrum, by the Ward identity with the factor `D`. -/
lemma tail_of_ward {S J : Measure ℝ} [IsFiniteMeasure S] {A C D η x R : ℝ} (hD : 0 ≤ D)
    (hw : ∀ r, Frequency.second S r = D*J.real (Icc (-r) r)) (hC : 0 ≤ C) (hη : 0 < η)
    (hη' : η ≤ 1/3) (hx : 0 ≤ x)
    (h : ∀ v : ℝ, 0 < v → |v^(-2/3:ℝ)*J.real (Icc (-v) v) - A| ≤ C*(v^η + (x/v^(2/3:ℝ))^η))
    (hR : 0 < R) :
    |R^(4/3:ℝ)*Frequency.tail S R - D*A/2| ≤ 3*C*D*(R^η + (x/R^(2/3:ℝ))^η) := by
  obtain ⟨y,hy⟩ : ∃ y, y = (x/R^(2/3:ℝ))^η/R^η := ⟨_,rfl⟩
  have hy₀ : 0 ≤ y := by rw [hy]; positivity
  have he : y*R^η = (x/R^(2/3:ℝ))^η := by rw [hy]; exact div_mul_cancel₀ _ (by positivity)
  refine le_trans (Frequency.tail_growth (A := D*A) (B := D*C*(1+y)) hR hη' (by positivity) ?_) ?_
  · intro r hr
    have hr' := hR.trans_le hr
    have hv : (x/r^(2/3:ℝ))^η ≤ y*r^η := by
      refine (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hx (by positivity)
        (Real.rpow_le_rpow hR.le hr (by norm_num))) hη.le).trans ?_
      rw [← he]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR.le hr hη.le) hy₀
    have hp : r^(2/3:ℝ)*r^(-2/3:ℝ) = 1 := by rw [← Real.rpow_add hr']; norm_num
    rw [hw,show D*J.real (Icc (-r) r) - r^(2/3:ℝ)*(D*A) =
      D*r^(2/3:ℝ)*(r^(-2/3:ℝ)*J.real (Icc (-r) r) - A) by
        rw [mul_sub,mul_assoc D (r^(2/3:ℝ)) _,← mul_assoc (r^(2/3:ℝ)) (r^(-2/3:ℝ)),hp]; ring,
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ D*r^(2/3:ℝ))]
    refine (mul_le_mul_of_nonneg_left ((h r hr').trans (mul_le_mul_of_nonneg_left
      (add_le_add_right hv _) hC)) (by positivity)).trans_eq ?_
    rw [Real.rpow_add hr' (2/3) η]
    ring
  · rw [← he]
    exact le_of_eq (by ring)

end Kpz.Profile.Optical
