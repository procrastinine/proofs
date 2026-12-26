import Kpz.Profile.WaveFrequencyRemainder

/-!
# The critical absolute frequency moment

After division by the squared lattice dispersion the moment at
order four thirds has a logarithm with coefficient three times the
optical coefficient. The constant term is given by two convergent
integrals, one over microscopic times and one over the profile.
The error after both subtractions tends to zero at a power rate.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Kpz.Profile

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ}

namespace Frequency

/-- The finite term after removal of the logarithm. -/
def endpointConstant (I : ℝ → Measure ℝ) (G : ℝ → ℝ) : ℝ :=
  ((∫ t in Ioi 0, timePart I G 0 t) + (3/2) * ∫ p in Ioi 0, profilePart G p) /
    momentNormalizer (4/3)

/-- The critical time integral splits into the residual and an integral of the profile. -/
lemma CriticalFamily.decomposition {I : ℝ → Measure ℝ} {δ B M L : ℝ} {m : ℕ}
    (h : CriticalFamily I G δ B M L m) (hg : Continuous G) (he : Function.Even G)
    {k : ℝ} (hk : 0 < |k|) (hk' : |k| ≤ 1)
    (hi : IntegrableOn (fun t => signal (I k) t * weight (4/3) t) (Ioi 0)) :
    (∫ t in Ioi 0, signal (I k) t * weight (4/3) t) =
      (∫ t in Ioi 0, timePart I G k t) + (3/2) * ∫ p in Ioi |k|, G p/p := by
  rw [← leading_integral he (abs_pos.mp hk)]
  refine (sub_eq_iff_eq_add'.mp ?_)
  rw [← integral_sub hi (h.timePart_integrable hg hk')]
  apply integral_congr_ae
  filter_upwards with t
  unfold timePart timeResidual
  ring

lemma endpoint_bound {x y z w m u : ℝ} (hm : 0 < m) (hxy : m*x = y+3/2*z)
    {y₀ z₀ C η L k : ℝ} (hk : 0 < k) (hk' : k ≤ 1)
    (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hy : |y-y₀| ≤ C*k^η) (hz : |z-u*log (1/k)-z₀| ≤ 2*L*k^(1/2:ℝ))
    (hw : w = (y₀ + (3/2)*z₀)/m) :
    |x - 3*(u/(2*m))*log (1/k) - w| ≤
      ((C+3*L)/m)*k^(min η (1/2)) := by
  have hlo := hy.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hk hk' (min_le_left η (1/2))) hC)
  have hhi := hz.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hk hk' (min_le_right η (1/2))) (by positivity))
  have he : x - 3*(u/(2*m))*log (1/k) - w =
      ((y-y₀)+(3/2)*(z-u*log (1/k)-z₀))/m := by
    rw [hw]
    field_simp
    linarith
  rw [he,abs_div,abs_of_pos hm]
  conv_rhs => rw [div_mul_eq_mul_div₀]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) hm.le
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/2)]
  linarith only [hlo,hhi]

/-- **The logarithm at the critical order.** The critical time integral of the signal at the momentum `k`
has the coefficient `3 coefficient G` in front of the logarithm and a constant term, which is
determined by the spectrum at the momentum zero and by the profile. -/
theorem CriticalFamily.expansion {I : ℝ → Measure ℝ} {δ B M L H : ℝ} {m : ℕ}
    (h : CriticalFamily I G δ B M L m) (hg : Continuous G) (he : Function.Even G)
    (hi : Integrable G) (hH : 0 ≤ H) (hl : ∀ p y : ℝ, |G p-G y| ≤ H*|p-y|^(1/2:ℝ)) :
    IntegrableOn (timePart I G 0) (Ioi 0) ∧ IntegrableOn (profilePart G) (Ioi 0) ∧
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k x : ℝ, 0 < |k| → |k| ≤ 1 →
      IntegrableOn (fun t => signal (I k) t * weight (4/3) t) (Ioi 0) →
      momentNormalizer (4/3)*x = ∫ t in Ioi 0, signal (I k) t * weight (4/3) t →
      |x - 3*Optical.coefficient G*log (1/|k|) - endpointConstant I G| ≤ C*|k|^η := by
  obtain ⟨C,η,hC,hη,hlim⟩ := h.timePart_limit hg hH hl
  have hn := momentNormalizer_pos (by norm_num : (0:ℝ)<4/3) (by norm_num)
  refine ⟨h.timePart_integrable hg (by simp),profilePart_integrable hg hi hl,
    (C+3*H) / momentNormalizer (4/3),min η (1/2),by positivity,by positivity,?_⟩
  intro k x hk hk' hs hx
  exact endpoint_bound hn (hx.trans (h.decomposition hg he hk hk' hs)) hk hk'
    hC.le hH (hlim k hk hk') (profilePart_limit hg hi hl hk hk') rfl

/-- The current spectra of the exchange chain at the critical order. -/
lemma exchange_family (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ δ B : ℝ, CriticalFamily (Ik q) G δ B 2 8 3 := by
  obtain ⟨δ,B,hδ,hδ',hB,hb⟩ := h.optical_transform hd hH h0 ht
  refine ⟨δ,B,fun _ => inferInstance,⟨hδ,hδ',hB,fun k v hv hk t => hb k v hv hk t⟩,fun k => ?_,
    by norm_num,fun k t _ => ?_⟩
  · rw [Measure.real,Ik_univ hH h0 ht]; norm_num
  · refine (signal_lipschitz hH h0 ht k 0 t).trans ?_
    rw [sub_zero]
    gcongr
    linarith [abs_nonneg t]

end Frequency

open Frequency

/-- The logarithmic expansion and the two integrability statements
that make the constant term unambiguous. -/
theorem StrongLimit.frequency_endpoint (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (hm : ∃ L : ℝ, 0 < L ∧ ∀ p y : ℝ, |p-y| ≤ 1 →
      |G p-G y| ≤ L*|p-y| * (1+Real.log |p-y|⁻¹)^11) :
    IntegrableOn (timePart (Ik q) G 0) (Ioi 0) ∧ IntegrableOn (profilePart G) (Ioi 0) ∧
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k : ℝ, 0 < |k| → |k| ≤ 1 →
      |freqMoment (Sk q k) (4/3) / Dk k^2 - 3*Optical.coefficient G*log (1/|k|) -
        endpointConstant (Ik q) G| ≤ C*|k|^η := by
  obtain ⟨L,hL,hl⟩ := h.holder hd hH h0 ht hm (by norm_num : (0:ℝ)<1/2) (by norm_num)
  obtain ⟨δ,B,hf⟩ := exchange_family h hd hH h0 ht
  obtain ⟨h₁,h₂,C,η,hC,hη,he⟩ := hf.expansion h.continuous (h.even hd hH h0 ht)
    (h.integrable hd hH h0 ht) hL.le hl
  refine ⟨h₁,h₂,C,η,hC,hη,fun k hk hk' => ?_⟩
  have hd' := (mul_pos (div_pos (by norm_num : (0:ℝ) < 2) pi_pos) hk).trans_le
    (Dk_ge_abs_jordan (hk'.trans (by linarith [pi_gt_three])))
  obtain ⟨hi,hs⟩ := signal_moment hd hH h0 ht hd' (by norm_num : (0:ℝ) < 4/3) (by norm_num)
  exact he k _ hk hk' hi hs.symm

end Kpz.Profile
