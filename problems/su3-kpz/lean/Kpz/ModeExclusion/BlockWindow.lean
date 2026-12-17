import Kpz.ModeExclusion.BlockPulse
import Kpz.ModeExclusion.BlockLimit

/-!
# Averaging the block spins over the observation window

The sum is the normalized total spin of one longer interval.
Its covariance is a single Fourier integral, even before taking
the microscopic scaling limit.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}

open Real MeasureTheory Kpz.Profile Kpz.Transport Kpz.Profile.UniformColour
open Kpz.Profile.UniformColour.Certificate Kpz.Profile.UniformColour.Certificate.Clock
open scoped ENNReal

variable {G : ℝ → ℝ} {N M t : ℕ}

lemma join_intervals (q : Matrix (Fin d) (Fin d) ℂ) (m M : ℕ) :
    (∑ i ∈ range M, qL q (↑(i*m):ℤ) m) = qL q 0 (M*m) := by
  induction M with
  | zero => simp [qL]
  | succ M ih =>
    rw [sum_range_succ,ih,Nat.succ_mul,qL,qL,qL,sum_range_add]
    simp only [Nat.cast_add,zero_add]

lemma first_window (ht : trace q = 0) (N M : ℕ) :
    powerPulse q N M 1 = (↑((√M*(N:ℝ):ℝ)⁻¹:ℝ) : ℂ) • qL q 0 (M*N^2) := by
  rw [powerPulse_first ht,averageBlock]
  simp only [blockSpin,← Finset.smul_sum,smul_smul,Complex.ofReal_inv,
    Complex.ofReal_mul,Complex.ofReal_natCast,mul_inv]
  congr 1
  exact join_intervals q (N^2) M

lemma interval_lag (hn : chi q = 1) (n : ℕ) (t : ℝ) :
    (⟪(swapBond d).U t (qL q 0 n),qL q 0 n⟫_ℂ).re =
      ∑ i ∈ range n, ∑ j ∈ range n, ct q t ((j:ℤ)-i) := by
  rw [qL,map_sum,sum_inner]
  simp only [inner_sum,Complex.re_sum,spin_entry hn,zero_add]

lemma first_fourier (hh : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (hn : chi q = 1)
    (hN : 0 < N) (hM : 0 < M) (t : ℕ) :
    (⟪forward (powerPulse q N M 1) N t,powerPulse q N M 1⟫_ℂ).re =
      cosineIncrement (fun p => chargeCos q (p/(√M*N)^2) ((N:ℝ)^3*t)) 1 := by
  have he : (√M*(N:ℝ))^2 = (↑(M*N^2):ℝ) := by
    rw [mul_pow,sq_sqrt (by positivity),Nat.cast_mul,Nat.cast_pow]
  rw [first_window ht,forward,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.re_ofReal_mul,interval_lag hn,
    ← mul_assoc,← sq,inv_pow,he,← div_eq_inv_mul,
    separation_average (ct q _) (M*N^2) (by positivity)]
  have hz := cosine_series (Nonlinear.summable_response hh h0 ht ((N:ℝ)^3*t)) (√M*N) 1
  rw [he] at hz
  exact hz.symm

end Kpz.ModeExclusion.Microscopic
