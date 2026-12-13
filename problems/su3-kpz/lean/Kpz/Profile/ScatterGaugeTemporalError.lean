import Kpz.Profile.ScatterGaugeTemporalScales

/-!
# Variance of the transported time phase at one mark

Both terms in the error estimate are independent of rapidity. The
first decreases as the reciprocal number of widths. The second goes
to zero at fixed scaled momentum when the largest width goes to zero.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Shear
open Scatter Scatter.Cell Cut Contact Contact.Scales Optical

variable {d n m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N M T u x t k s B : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {C : Cutoff} {a : Fin (d-1)} {p : Place}
  {e : Fin m → ℝ} {i : Fin m}

def shearError (n m : ℕ) (D H η T : ℝ) :=
  32*π*(H^2*(D+1)*n)/m + 2*(9*H*η^2*T)^2

lemma shearError_nonneg {D H : ℝ} (hd : 0 ≤ D) : 0 ≤ shearError n m D H η T := by
  unfold shearError
  positivity

private lemma covariance_scaled {D H y : ℝ} (hm : 0 < (m:ℝ)) (hd : 0 ≤ D) (hy : 1 ≤ y) :
    32*π*(m*(H*N^2/(y^2*m))^2*(D*y^2+6*m*(1/(6*m)))*n) ≤
      32*π*(H^2*(D+1)*n)/m*N^4 := by
  have hy' : 0 < y := by linarith
  have hy2 := one_le_pow₀ (n := 2) hy
  have hy4 : y^2 ≤ y^4 := pow_le_pow_right₀ hy (by decide)
  have hh : D*y^2+1 ≤ (D+1)*y^4 := by nlinarith [mul_le_mul_of_nonneg_left hy4 hd]
  rw [show 6*(m:ℝ)*(1/(6*m))=1 by field_simp]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (show 0 ≤ m*(H*N^2/(y^2*m))^2 by positivity))
    (Nat.cast_nonneg n)) (show 0 ≤ 32*π by positivity)).trans_eq ?_
  field_simp

private lemma offset_scaled {H y : ℝ} (hm : 0 < (m:ℝ)) (hy : 1 ≤ y)
    (hn : 0 < N) (hk : |k| ≤ T/N^2) :
    2*(m*(H*N^2/(y^2*m))*(9*(N*η)^2*y^2)*Dk k^2)^2 ≤
      2*(9*H*η^2*T)^2*N^4*Dk k^2 := by
  have hy' : 0 < y := by linarith
  have h := pow_le_pow_left₀ (Dk_nonneg _) ((Dk_le_abs _).trans hk) 2
  convert mul_le_mul_of_nonneg_left h
    (show 0 ≤ 2*(m*(H*N^2/(y^2*m))*(9*(N*η)^2*y^2))^2*Dk k^2 by positivity) using 1
  · ring
  field_simp

lemma shear_bound {D H y : ℝ} (hm : 0 < (m:ℝ)) (hd : 0 ≤ D) (hy : 1 ≤ y)
    (hn : 0 < N) (hk : |k| ≤ T/N^2) :
    32*π*(m*(H*N^2/(y^2*m))^2*(D*y^2+6*m*(1/(6*m)))*n)*Dk k^2 +
      2*(m*(H*N^2/(y^2*m))*(9*(N*η)^2*y^2)*Dk k^2)^2 ≤
      shearError n m D H η T*N^4*Dk k^2 := by
  rw [shearError,add_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (covariance_scaled hm hd hy) (sq_nonneg _))
    (offset_scaled hm hy hn hk)

def shearRaw (J : JointRows hS q Q κ) (C : Cutoff) (a : Fin (d-1)) (e : Fin m → ℝ)
    (N s : ℝ) (p : Place) := raw J (temporalMarks a e N p) (temporalCoeffs C a e N s p)

lemma mark_error (a : Fin (d-1)) (f : Family e η) (hB : Envelope C d B)
    (hs : |s| ≤ 1) (hp : p ∈ zone) (hn : 0 < N)
    (hM : ∀ i, 8 ≤ N*e i ∧ (d:ℝ) ≤ N*e i) (j : Fin n)
    (J : JointRows hS (S.V.T j) (normalizedProbe (S.V.T j)) κ) (T : ℝ) :
    ∀ᵐ k ∂brillouin, |k| ≤ T/N^2 →
      (∫ z, ‖shearRaw J C a e N s p (k,z)‖^2 ∂κ k) ≤
        shearError n m (timeScale a) (timeMass a B) η T*N^4*Dk k^2 := by
  have h := temporal_scales a f hB hs hp hn hM
  have hu : 0 ≤ 9*(N*η)^2*(1+|p.2|)^2 := by positivity
  filter_upwards [h.translation hu (family_upper a f hp hn hM) j J] with k hk hk'
  exact (hk _ h).trans (shear_bound f.count_pos (scale_pos a).le (by simp) hn hk')

end Kpz.Profile.Gauge.Shear
