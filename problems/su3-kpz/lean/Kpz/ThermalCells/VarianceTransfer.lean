import Kpz.ThermalCells.ArcTransfer
import Kpz.ThermalTransport.CurrentVariance

/-!
# The variance of the integrated current per cell and per site

The integrated current of the cells and that of the sites differ by a bounded
observable. At a fixed time the variance for the cells is therefore at most a
multiple of the variance for the sites, up to a logarithm of the time.
-/

noncomputable section

open MeasureTheory Finset Filter Kpz.Setting
open scoped InnerProductSpace Topology

namespace Kpz.ThermalTransport.Equilibrium

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Equilibrium H) {m : ℕ} [NeZero m] {a b : H}

/-- The variance of the time integral of a vector at a fixed momentum. -/
def timeVariance (a : H) (k t : ℝ) : ℝ := ∫ ω, fejer t ω ∂E.μ a k

lemma timeVariance_nonneg (a : H) (k t : ℝ) : 0 ≤ E.timeVariance a k t :=
  integral_nonneg fun ω => fejer_nonneg t ω

lemma fejer_integrable' (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) : Integrable (fejer t) μ :=
  (integrable_const (t^2)).mono' (fejer_continuous t).aestronglyMeasurable
    (ae_of_all _ fun ω => fejer_norm t ω)

lemma timeVariance_smul (ha : a ∈ E.core) (z : ℂ) (k t : ℝ) :
    E.timeVariance (z • a) k t = ‖z‖^2*E.timeVariance a k t := by
  rw [timeVariance,E.measure_smul ha,integral_smul_measure,
    ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,timeVariance]

lemma timeVariance_sub (ha : a ∈ E.core) (hb : b ∈ E.core) (k t : ℝ) :
    E.timeVariance (a-b) k t ≤ 2*(E.timeVariance a k t + E.timeVariance b k t) := by
  have h := congrArg (fun μ : Measure ℝ => ∫ ω, fejer t ω ∂μ) (E.measure_parallelogram ha hb k)
  have hi (a : H) := fejer_integrable' (E.μ a k) t
  rw [integral_add_measure (hi _) (hi _),
    integral_add_measure ((hi a).add_measure (hi b)) ((hi a).add_measure (hi b)),
    integral_add_measure (hi _) (hi _)] at h
  have := E.timeVariance_nonneg (a+b) k t
  unfold timeVariance at *
  linarith

lemma total_sub (ha : a ∈ E.core) (hb : b ∈ E.core) (k : ℝ) :
    (E.μ (a-b) k).real Set.univ ≤ 2*((E.μ a k).real Set.univ + (E.μ b k).real Set.univ) := by
  have h := congrArg (fun μ : Measure ℝ => μ.real Set.univ) (E.measure_parallelogram ha hb k)
  rw [measureReal_add_apply,measureReal_add_apply,measureReal_add_apply] at h
  linarith [(measureReal_nonneg : 0 ≤ (E.μ (a+b) k).real Set.univ)]

/-- If the mass at low frequencies is that of a time derivative, the variance is bounded up to a
logarithm. -/
lemma timeVariance_derivative {k D : ℝ} (hD : ∀ w, E.band a k w ≤ D*w^2) {t : ℝ} (ht : 0 < t)
    {n : ℕ} (hn : t ≤ 2^n) :
    E.timeVariance a k t ≤ 16*D*(n+1) + 4*(E.μ a k).real Set.univ := by
  have hi (j : ℕ) : Integrable (fun ω => 16*t^2*(1/4:ℝ)^j*
      (Set.Icc (-(2^j/t)) (2^j/t)).indicator (1 : ℝ → ℝ) ω) (E.μ a k) :=
    ((integrable_const (1:ℝ)).indicator measurableSet_Icc).const_mul _
  refine (integral_mono (fejer_integrable' _ t) ((integrable_finsetSum _ fun j _ => hi j).add
    (integrable_const (4:ℝ))) fun ω => Spectrum.fejer_dyadic ht hn ω).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_finsetSum _ fun j _ => hi j) (integrable_const _),
    integral_finsetSum _ fun j _ => hi j,integral_const,smul_eq_mul,mul_comm _ (4:ℝ)]
  refine add_le_add ?_ le_rfl
  have h (j : ℕ) : ∫ ω, 16*t^2*(1/4:ℝ)^j*
      (Set.Icc (-(2^j/t)) (2^j/t)).indicator (1 : ℝ → ℝ) ω ∂E.μ a k ≤ 16*D := by
    rw [integral_const_mul,integral_indicator_one measurableSet_Icc]
    have h₁ : 16*t^2*(1/4:ℝ)^j*E.band a k (2^j/t) ≤ 16*t^2*(1/4:ℝ)^j*(D*(2^j/t)^2) :=
      mul_le_mul_of_nonneg_left (hD _) (by positivity)
    refine h₁.trans (le_of_eq ?_)
    have h₂ : ((2:ℝ)^j)^2 = 4^j := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
    rw [div_pow (2^j) t,h₂,one_div,inv_pow]
    field_simp
  refine (Finset.sum_le_sum fun j _ => h j).trans (le_of_eq ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  push_cast; ring

variable {E}

lemma variance_time (A : Charge E) (k t : ℝ) :
    A.spectrum.variance k t = A.correlation.χ⁻¹*E.timeVariance A.j k t := by
  change ∫ ω, fejer t ω ∂(ENNReal.ofReal A.correlation.χ⁻¹ • E.μ A.j k) = _
  rw [integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr A.correlation.χ_pos.le)]
  rfl

namespace Balance
variable (B : E.Balance m) (A : Charge E) (ha : A.q = ∑ i, B.q i)
    (hp : 0 < (E.phi (∑ i, B.q i) (∑ i, B.q i) 0 0).re)

include ha in
lemma measure_identity (k : ℝ) : (B.charge hp).spectrum.I k =
    ENNReal.ofReal A.correlation.χ⁻¹ • E.μ (B.cutSum k) (m*k) := by
  have hA : A.correlation.χ = (E.phi (∑ i, B.q i) (∑ i, B.q i) 0 0).re := by
    rw [A.susceptibility,E.static_sum A.spin,ha]
  change ENNReal.ofReal (B.charge hp).correlation.χ⁻¹ • (E.induced m).μ (averaged B.cut) k = _
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hχ := A.correlation.χ_pos
  rw [E.induced_measure B.cut_mem,smul_smul,← ENNReal.ofReal_mul
    (inv_nonneg.mpr (B.charge hp).correlation.χ_pos.le),B.susceptibility,← hA,cutSum]
  congr 2
  field_simp

include ha in
/-- **The variance for the cells and for the sites.** -/
theorem variance_comparison : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℝ) {t : ℝ}, 0 < t → ∀ {n : ℕ}, t ≤ 2^n →
    ‖phaseSum m k‖^2*A.spectrum.variance (m*k) t ≤
      2*(B.charge hp).spectrum.variance k t + C*(n+1) := by
  obtain ⟨D,hD₀,hD⟩ := B.cutSum_error A ha
  obtain ⟨F,hF₀,hF⟩ := A.spectrum.currentBound
  obtain ⟨F',hF'₀,hF'⟩ := (B.charge hp).spectrum.currentBound
  have hχ := A.correlation.χ_pos
  have hχ' := inv_pos.mpr hχ
  refine ⟨2*A.correlation.χ⁻¹*(16*D) + 16*(F' + m^2*F),by positivity,fun k t ht n hn => ?_⟩
  have hu := B.cutSum_mem k
  have hv := E.core.smul_mem (phaseSum m k) A.current
  have he := E.core.sub_mem hu hv
  have h₁ := E.timeVariance_sub hu he (m*k) t
  rw [sub_sub_cancel,E.timeVariance_smul A.current] at h₁
  have h₂ := E.timeVariance_derivative (hD k (m*k)) ht hn
  have h₃ := E.total_sub hu hv (m*k)
  have h₄ : A.correlation.χ⁻¹*(E.μ (B.cutSum k) (m*k)).real Set.univ ≤ F' := by
    have h := hF' k
    rw [B.measure_identity A ha hp,measureReal_ennreal_smul_apply,
      ENNReal.toReal_ofReal hχ'.le] at h
    exact h
  have h₅ : A.correlation.χ⁻¹*(E.μ (phaseSum m k • A.j) (m*k)).real Set.univ ≤ m^2*F := by
    have h : A.correlation.χ⁻¹*(E.μ A.j (m*k)).real Set.univ ≤ F := by
      have h := hF (m*k)
      change (ENNReal.ofReal A.correlation.χ⁻¹ • E.μ A.j (m*k)).real Set.univ ≤ F at h
      rwa [measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal hχ'.le] at h
    rw [E.measure_smul A.current,measureReal_ennreal_smul_apply,
      ENNReal.toReal_ofReal (sq_nonneg _),mul_left_comm]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (phaseSum_bound m k) 2) h
      (by positivity) (by positivity)
  have h₆ : (B.charge hp).spectrum.variance k t =
      A.correlation.χ⁻¹*E.timeVariance (B.cutSum k) (m*k) t := by
    rw [Spectrum.variance,B.measure_identity A ha hp,integral_smul_measure,
      ENNReal.toReal_ofReal hχ'.le]
    rfl
  rw [variance_time,h₆,mul_left_comm]
  have hn₀ : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have h₇ : A.correlation.χ⁻¹*(E.μ (B.cutSum k - phaseSum m k • A.j) (m*k)).real Set.univ ≤
      2*(F' + m^2*F) := by
    have := mul_le_mul_of_nonneg_left h₃ hχ'.le
    linarith
  have h₈ := mul_le_mul_of_nonneg_left h₁ hχ'.le
  have h₉ := mul_le_mul_of_nonneg_left h₂ hχ'.le
  have h₁₀ : 0 ≤ 16*(F' + m^2*F)*n := by positivity
  nlinarith

end Balance
end Kpz.ThermalTransport.Equilibrium
