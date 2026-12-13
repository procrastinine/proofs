module

public import Mbl.Memory.Chain

/-!
# A memory time exponential in the square of the logarithm

For a fixed interaction range, take the number of shells proportional to
the logarithm of the reciprocal field strength. The failure probability
for bounded conditional densities and the operator norm error both decay
as powers of that strength. The time interval grows faster than every
fixed power of its reciprocal. All choices are explicit below.

-/

@[expose] public section

noncomputable section

namespace Mbl.Memory

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Ising

open MeasureTheory Mbl.Probability
open scoped ENNReal

namespace Chain

/-- Binary scale `2⁻ⁿ`. -/
def dyadic (n : ℕ) : ℝ := ((2 : ℝ) ^ n)⁻¹

theorem dyadic_pos (n : ℕ) : 0 < dyadic n := by unfold dyadic; positivity

theorem dyadic_le_half {n : ℕ} (hn : 1 ≤ n) : dyadic n ≤ 1 / 2 := by
  rw [dyadic, one_div, inv_le_inv₀ (by positivity) (by norm_num)]
  exact le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ 1) (pow_le_pow_right₀ (by norm_num) hn)

theorem dyadic_add (n m : ℕ) : dyadic (n + m) = dyadic n * dyadic m := by
  simp only [dyadic, pow_add, mul_inv]

theorem shells_le_exp {L : ℕ} (hL : 1 ≤ L) : 2 * (2 * (L : ℝ) + 1) ≤ 2 ^ (3 * L) := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Nat.mul_succ, pow_add]
    push_cast
    linarith [show (0 : ℝ) ≤ n by positivity]

theorem dyadic_small {L : ℕ} (hL : 1 ≤ L) (b d : ℕ) :
    (2 * (L : ℝ) + 1) * dyadic ((d + b + 3) * L) ≤
      dyadic (b * L) * dyadic (d * L) / 2 := by
  rw [show (d + b + 3) * L = (b * L + d * L) + 3 * L by ring, dyadic_add, dyadic_add]
  have hn : (2 * (L : ℝ) + 1) * dyadic (3 * L) ≤ 1 / 2 := by
    rw [dyadic, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith [shells_le_exp hL]
  have hp := mul_le_mul_of_nonneg_left hn
    (mul_nonneg (dyadic_pos (b * L)).le (dyadic_pos (d * L)).le)
  linarith

theorem dyadic_error {L : ℕ} (hL : 1 ≤ L) {b : ℕ} (hb : 1 ≤ b) (d k : ℕ) :
    2 * (dyadic (b * L) / (1 - dyadic (b * L))) +
      2 ^ ((b * k + d) * L) *
        (2 * (dyadic (b * L) * dyadic (d * L) / 2) * dyadic (b * L) ^ k) ≤
      5 * dyadic (b * L) := by
  have hle := dyadic_le_half (show 1 ≤ b * L from Nat.mul_pos hb hL)
  have hdiv : dyadic (b * L) / (1 - dyadic (b * L)) ≤ 2 * dyadic (b * L) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [dyadic_pos (b * L)]
  have he : (2 : ℝ) ^ ((b * k + d) * L) *
      (2 * (dyadic (b * L) * dyadic (d * L) / 2) * dyadic (b * L) ^ k) =
        dyadic (b * L) := by
    rw [show (b * k + d) * L = (b * L) * k + d * L by ring, pow_add, pow_mul _ (b * L)]
    unfold dyadic
    rw [inv_pow]
    field_simp
  linarith

variable {I : Type*} [DecidableEq I] [Fintype I] {p : I → ℤ} {R : ℕ} {W : Bits I → ℝ}
    {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ] {q : ℝ → ℝ≥0∞}

/-- Uniform finite-volume memory for arbitrary one-coordinate concentration
functions. For `n` shells of width `R`, the final radius is `L = nR`.
The integer `d` sets the classical gap, while `b` sets the memory accuracy.
The exceptional event allows a transverse field chosen after the disorder. -/
theorem memory_dyadic (hp : Function.Injective p) (hR : 1 ≤ R)
    (hw : FiniteRange p R W) (hμ : ∀ i, ConditionalBound μ i q) (j : I)
    {n : ℕ} (hn : 1 ≤ n) {b : ℕ} (hb : 1 ≤ b) (d : ℕ) :
    let L := n * R
    μ {h | ∃ V, (∀ i ∈ ball p j R n, |V i| ≤ dyadic ((d + b + 3) * L)) ∧
      ¬ MemoryWindow (energy W h) V j (2 ^ ((b * n + d) * L)) (5 * dyadic (b * L))} ≤
        (2 : ℝ≥0∞) ^ (4 * L) * q (dyadic (d * L)) := by
  cases n with
  | zero => omega
  | succ k =>
    let L := (k + 1) * R
    have hL : 1 ≤ L := Nat.mul_pos hn hR
    have ha := dyadic_le_half (Nat.mul_pos hb hL)
    have hbnd := memory_failure_measure (k := k) (j := j) hp hR hw
      (fun i _ => hμ i) (dyadic_pos _).le (dyadic_pos (d * L))
      (dyadic_pos (b * L)).le (by linarith) (dyadic_small hL b d)
      (by linarith) (dyadic_error hL hb d (k + 1))
    simpa only [L, Nat.mul_assoc] using hbnd

theorem dyadic_density (ρ : ℝ≥0∞) (L : ℕ) :
    (2 : ℝ≥0∞) ^ (4 * L) * (ρ * ENNReal.ofReal (dyadic (5 * L))) =
      ρ * ENNReal.ofReal (dyadic L) := by
  have he : (2 : ℝ) ^ (4 * L) * dyadic (5 * L) = dyadic L := by
    rw [show 5 * L = 4 * L + L by omega, dyadic_add, ← mul_assoc]
    simp [dyadic]
  have hcast := congrArg ENNReal.ofReal he
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat] at hcast
  exact (mul_left_comm _ ρ _).trans (congrArg (ρ * ·) hcast)

/-- Bounded conditional densities suffice for a power-law error probability.
In a nearest-neighbor chain, fields bounded by `2^(-9 n)` give memory
through time `2^(n² + 5 n)` with operator error at most `5 * 2^(-n)`.
The bound is simultaneous in every choice of transverse fields in the
specified interval and places no condition outside it. -/
theorem memory_density (hp : Function.Injective p) (hR : 1 ≤ R)
    (hw : FiniteRange p R W) {ρ : ℝ≥0∞}
    (hμ : ∀ i, ConditionalBound μ i (fun s => ρ * ENNReal.ofReal s)) (j : I)
    {n : ℕ} (hn : 1 ≤ n) :
    let L := n * R
    μ {h | ∃ V, (∀ i ∈ ball p j R n, |V i| ≤ dyadic (9 * L)) ∧
      ¬ MemoryWindow (energy W h) V j (2 ^ ((n + 5) * L)) (5 * dyadic L)} ≤
        ρ * ENNReal.ofReal (dyadic L) := by
  have hm := memory_dyadic hp hR hw hμ j hn (le_refl 1) 5
  let L := n * R
  dsimp only at hm ⊢
  rw [one_mul, one_mul] at hm
  exact hm.trans_eq (dyadic_density ρ L)

/-- The usual finite Ising chain, or a chain with missing sites. The
longitudinal fields are independent with densities bounded above by `ρ`.
The bond strengths are arbitrary and the chain length is unrestricted. -/
theorem ising_memory (hp : Function.Injective p) {J : I → I → ℝ}
    (hJ : ∀ i k, J i k ≠ 0 → |p i - p k| ≤ 1)
    (ν : I → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] {ρ : ℝ≥0∞}
    (hν : ∀ i, ν i ≤ ρ • volume) (j : I) {n : ℕ} (hn : 1 ≤ n) :
    Measure.pi ν {h | ∃ V, (∀ i ∈ ball p j 1 n, |V i| ≤ dyadic (9 * n)) ∧
      ¬ MemoryWindow (energy (bonds J) h) V j (2 ^ ((n + 5) * n)) (5 * dyadic n)} ≤
        ρ * ENNReal.ofReal (dyadic n) := by
  have hw : FiniteRange p 1 (bonds J) := finiteRange_bonds (by simpa using hJ)
  simpa only [mul_one] using memory_density hp (le_refl 1) hw
    (fun i => conditionalBound_pi ν (intervalBound_of_dominated (hν i))) j hn

end Chain

end Ising
end Mbl.Memory
