import Kpz.Profile.WaveDerivative
import Kpz.Profile.WaveExponent

/-!
# The space and time coordinates of a Poisson phase

The same width M is used in both Green coefficients, but the two
coordinates scale by different powers of N. The first moments use
the approximation in the charge state. All second moments follow
from the individual row losses.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


open Scatter.Cell
open scoped NNReal

variable {C : Cutoff} {B M N U x t L k α ε H : ℝ}

namespace JointRows

variable {J : JointRows hS q Q κ}

variable [IsMarkovKernel κ]

theorem Derivative.scaled_error (g : J.Derivative C L (ε*N) N k)
    (hb : UniformBounds C d B) (hc : Constants d B L H)
    (hk : J.Regular k) (hm : 4 ≤ ε*N) (hn : 1 ≤ N) (hl : 1 ≤ log (2*N))
    (he : 0 < ε) (hu : ε < 1/4) :
    let f := fun z => |-(N^2)*k-N^2*J.band C 0 (ε*N) (k,z)| +
      |N^3*J.ω (k,z)-N^3*J.band C 1 (ε*N) (k,z)|
    Integrable f (κ k) ∧ (∫ z, f z ∂κ k) ≤
      H * Dk k^2 * N^4 * ε * log (2*N)^7 + H / N^27 := by
  let a (z) := |-k - J.band C 0 (ε*N) (k,z)|
  let b (z) := |J.ω (k,z) - J.band C 1 (ε*N) (k,z)|
  have ha : Integrable a (κ k) :=
    ((integrable_const (-k)).sub (J.band_integrable hb hm 0 k)).abs
  have hb' : Integrable b (κ k) :=
    (hk.2.2.sub (J.band_integrable hb hm 1 k)).abs
  have e₁ (z) : |-(N^2)*k-N^2*J.band C 0 (ε*N) (k,z)| = N^2*a z := by
    unfold a
    rw [neg_mul,← mul_neg,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have e₂ (z) : |N^3*J.ω (k,z)-N^3*J.band C 1 (ε*N) (k,z)| = N^3*b z := by
    unfold b
    rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ N^3)]
  simp only [e₁,e₂]
  refine ⟨(ha.const_mul _).add (hb'.const_mul _),?_⟩
  rw [integral_add (ha.const_mul _) (hb'.const_mul _),integral_const_mul,integral_const_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left g.space (sq_nonneg _))
    (mul_le_mul_of_nonneg_left g.time (by positivity : 0 ≤ N^3))).trans
  have hn' := zero_lt_one.trans_le hn
  have hL := hc.positive
  have h₁ : N^2 * N^(-123:ℝ) ≤ 1 / N^27 := by
    rw [← Real.rpow_natCast,← Real.rpow_add hn',one_div,← Real.rpow_natCast,
      ← Real.rpow_neg hn'.le]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have h₂ : N^3 * N^(-123:ℝ) ≤ 1 / N^27 := by
    rw [← Real.rpow_natCast,← Real.rpow_add hn',one_div,← Real.rpow_natCast,
      ← Real.rpow_neg hn'.le]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  calc
    _ = L * Dk k^2 * N^4 * ε^2 * log (2*N)^7 +
        L * Dk k^2 * N^4 * ε * log (2*N)^7 +
        L * (N^2*N^(-123:ℝ)) + L * (N^3*N^(-123:ℝ)) := by ring
    _ ≤ L * Dk k^2 * N^4 * ε * log (2*N)^7 +
        L * Dk k^2 * N^4 * ε * log (2*N)^7 +
        L * (1/N^27) + L * (1/N^27) := by
      have he' : ε^2 ≤ ε := by nlinarith
      gcongr
    _ = 2*L * Dk k^2 * N^4 * ε * log (2*N)^7 + 2*L/N^27 := by ring
    _ ≤ _ := by gcongr <;> exact hc.discrepancy

theorem scaled_second (hk : J.Good k)
    (hb : UniformBounds C d B) (hc : Constants d B L H)
    (hm : 4 ≤ M) (hn : 1 ≤ N) :
    let f := fun z => (N^2*J.band C 0 M (k,z))^2 + (N^3*J.band C 1 M (k,z))^2
    Integrable f (κ k) ∧ (∫ z, f z ∂κ k) ≤ H * Dk k^2 * N^6 := by
  obtain ⟨ha,ha'⟩ := J.band_second hk hb hm 0
  obtain ⟨hb,hb'⟩ := J.band_second hk hb hm 1
  simp only [Fin.val_zero,pow_zero,div_one] at ha'
  simp only [Fin.val_one,pow_one] at hb'
  simp only [mul_pow]
  refine ⟨(ha.const_mul _).add (hb.const_mul _),?_⟩
  rw [integral_add (ha.const_mul _) (hb.const_mul _),integral_const_mul,integral_const_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left ha' (sq_nonneg _))
    (mul_le_mul_of_nonneg_left hb' (sq_nonneg _))).trans
  let A := densityConstant d B * windowConstant d
  have he : (A * Dk k / M)^2 ≤ (A * Dk k)^2 := by
    rw [div_pow]
    apply div_le_self (sq_nonneg _) (one_le_pow₀ (by linarith))
  calc
    _ ≤ (N^3)^2 * (A * Dk k)^2 + (N^3)^2 * (A * Dk k)^2 := by
      have h : N^2 ≤ N^3 := pow_le_pow_right₀ hn (by decide)
      gcongr
    _ = 2 * A^2 * Dk k^2 * N^6 := by ring
    _ ≤ _ := by gcongr; exact hc.second

variable {X : Type*} [MeasurableSpace X] {r : ℝ≥0} {ν : Measure X} [IsProbabilityMeasure ν]
  {F : ℝ × Ω → X → ℂ}

def coordinates (J : JointRows hS q Q κ) (C : Cutoff) (M N : ℝ)
    (r : ℝ≥0) (ν : Measure X) (F : ℝ × Ω → X → ℂ) (p : ℝ × Ω) : PhaseState :=
  (J.ω p,N^2*J.band C 0 M p,N^3*J.band C 1 M p,poissonLoss r ν (F p))

omit [IsMarkovKernel κ] in
lemma coordinates_measurable (J : JointRows hS q Q κ) (C : Cutoff) (M N : ℝ)
    (hm : Measurable (Function.uncurry F)) :
    Measurable (J.coordinates C M N r ν F) := by
  have h : Measurable (fun p => ∫ x, F p x ∂ν) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  exact J.frequency.prodMk ((measurable_const.mul (J.measurable_band _ _ _)).prodMk
    ((measurable_const.mul (J.measurable_band _ _ _)).prodMk
      (measurable_const.mul (measurable_const.sub h.re))))

end JointRows

end Kpz.Profile.Cut
