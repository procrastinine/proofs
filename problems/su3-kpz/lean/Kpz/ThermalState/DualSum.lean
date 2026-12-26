import Kpz.ThermalState.DualLocality
import Kpz.ThermalState.RowSum

/-!
# The dual of a modulated spin sum

For arbitrary complex coefficients we compute the pairing with the
corresponding sum of dual spins. A bound on the dual norm then controls
the original spin fluctuations from below.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
variable {d n : ℕ} [NeZero d]

section General

variable (H : Matrix (Cfg d n) (Cfg d n) ℂ) (β : ℝ) (s : Finset (Fin n)) (q : One d) (f : Fin n → ℂ)

/-- A spin wave, allowing arbitrary sites and complex amplitudes. -/
def weightedSpin := ∑ i ∈ s, f i • loc i q

/-- The dual sum uses conjugate amplitudes. -/
def weightedDual := ∑ i ∈ s, star (f i) • dual H i β q

/-- Squared norm of the modulation on the chosen sites. -/
def amplitudeSq := ∑ i ∈ s, ‖f i‖^2

theorem amplitudeSq_nonneg : 0 ≤ amplitudeSq s f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem weightedDual_pair (hH : Hᴴ = H) (hq : trace q = 0) :
    gibbs H β (weightedDual H β s q f * weightedSpin s q f) =
      (amplitudeSq s f:ℂ) * ntr (qᴴ * q) := by
  rw [weightedDual, Finset.sum_mul, gibbs_sum, amplitudeSq, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Matrix.smul_mul, gibbs_smul, weightedSpin, Finset.mul_sum, gibbs_sum]
  simp only [Matrix.mul_smul, gibbs_smul, gibbs_dual_site H i β q hH hq, mul_ite, mul_zero,
    Finset.sum_ite_eq, ite_eq_left hi, Complex.star_def, ← mul_assoc, Complex.conj_mul',
    Complex.ofReal_pow]

theorem weightedDual_away (hq : trace q = 0) {B : Matrix (Cfg d n) (Cfg d n) ℂ}
    (hB : ∀ i ∈ s, (siteMU i).Comm B) :
    gibbs H β (weightedDual H β s q f * B) = 0 := by
  rw [weightedDual, Finset.sum_mul, gibbs_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Matrix.smul_mul, gibbs_smul, gibbs_dual_away H i β q hq (hB i hi), mul_zero]

theorem weightedDual_pair_sub (hH : Hᴴ = H) (hq : trace q = 0)
    {B : Matrix (Cfg d n) (Cfg d n) ℂ} (hB : ∀ i ∈ s, (siteMU i).Comm B) :
    gibbs H β (weightedDual H β s q f * (weightedSpin s q f - B)) =
      (amplitudeSq s f:ℂ) * ntr (qᴴ * q) := by
  rw [Matrix.mul_sub, gibbs_sub, weightedDual_away H β s q f hq hB, sub_zero,
    weightedDual_pair H β s q f hH hq]

end General

variable (η : Bond d) (β : ℝ) (s : Finset (Fin (n+1))) (q : One d) (f : Fin (n+1) → ℂ)

/-- The second moment of a sum of dual spins, for any state in which they decorrelate exponentially. -/
theorem weightedDual_gram {H : Matrix (Cfg d (n+1)) (Cfg d (n+1)) ℂ} {C : ℝ}
    (hg : ∀ i j, ‖gibbs H β (dual H i β q * (dual H j β q)ᴴ)‖ ≤ C^2 * (1/2) ^ (offset i j).natAbs) :
    let D := weightedDual H β s q f
    (gibbs H β (D * Dᴴ)).re ≤ 3 * C^2 * amplitudeSq s f := by
  let D (i : Fin (n+1)) := star (f i) • dual H i β q
  have hterm (i j : Fin (n+1)) :
      ‖gibbs H β (D i * (D j)ᴴ)‖ ≤ C^2 * (‖f i‖ * ‖f j‖ * (1/2) ^ (offset i j).natAbs) := by
    unfold D
    rw [conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.mul_smul, gibbs_smul,
      gibbs_smul, norm_mul, norm_mul, norm_star]
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hg i j) (norm_nonneg _)) (norm_nonneg _)) ?_
    exact le_of_eq (by ring)
  change (gibbs H β ((∑ i ∈ s, D i) * (∑ i ∈ s, D i)ᴴ)).re ≤ 3 * C^2 * amplitudeSq s f
  rw [conjTranspose_sum, Finset.sum_mul, gibbs_sum]
  refine le_trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)) ?_
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, C^2 * (‖f i‖ * ‖f j‖ * (1/2) ^ (offset i j).natAbs) := by
      apply norm_sum_le_of_le
      intro i _
      rw [Finset.mul_sum, gibbs_sum]
      exact norm_sum_le_of_le _ fun j _ => hterm i j
    _ ≤ _ := by
      simp only [← Finset.mul_sum]
      rw [mul_comm 3, mul_assoc]
      exact mul_le_mul_of_nonneg_left (geom_half_quadratic s fun i => ‖f i‖) (sq_nonneg _)

/-- The dual bound is uniform in the length and in the spatial
modulation, including long-wavelength Fourier waves. -/
theorem weightedDual_bound (hq : trace q = 0) :
    let H := η.HZ 0 (n+1)
    let D := weightedDual H β s q f
    (gibbs H β (D * Dᴴ)).re ≤ 3 * (dualBound η β q)^2 * amplitudeSq s f :=
  weightedDual_gram β s q f fun i j => dual_gram η i β q hq j

end Kpz.ThermalState
