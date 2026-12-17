import Kpz.ThermalTransport.UniformSteps

/-!
# Spatial cutoff for a string of rows

For a fixed lag m we may localize using a larger accuracy parameter
than for the other lags. Taking the maximum of U⁸ and |m| leaves
an absolutely summable majorant for the error, while the support
radius still grows much more slowly than |m|.
-/

noncomputable section
open Filter Real Kpz.Setting Kpz.Yangian Kpz.ThermalCurrent
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport

variable {d P N U V r B n s : ℕ} [NeZero d] {η : Bond d} {β M K : ℝ}
    {G : GibbsLimit η β} {q : One d} {S : Set (Loc d)}

def lengthFactor (K : ℝ) (P N : ℕ) := 2*K*((2*P+N+3:ℕ):ℝ)*81+4

theorem bufferLength_log (hK : 0 < K) (P N : ℕ) (hU : 2 ≤ U) (hl : 1 ≤ log (U:ℝ))
    {j : ℕ} (hj : j ≤ 8) :
    3+(bufferLength K P N (U^j):ℝ) ≤ lengthFactor K P N * (log (U:ℝ))^2 := by
  have h₁ : 2 ≤ (U:ℝ) := by exact_mod_cast hU
  have h₂ := log_le_log (by norm_num : (0:ℝ)<2) h₁
  have h₃ : (j:ℝ) ≤ 8 := by exact_mod_cast hj
  have h₄ : log (2*((U^j:ℕ):ℝ)) ≤ 9*log U := by
    rw [Nat.cast_pow,log_mul (by norm_num) (by positivity),log_pow]; nlinarith
  have h₅ : 0 ≤ log (2*((U^j:ℕ):ℝ)) := log_nonneg (by
    rw [Nat.cast_pow]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith)))
  refine (add_le_add_right (bufferLength_bound hK P N (U^j)) 3).trans ?_
  have h₆ : 1 ≤ log (U:ℝ)^2 := one_le_pow₀ hl
  calc
    _ ≤ 3 + (2*K*((2*P+N+3:ℕ):ℝ) * (9*log U)^2 + 1) := by gcongr
    _ ≤ _ := by unfold lengthFactor; nlinarith

theorem bufferLength_small (hK : 0 < K) (P N : ℕ) :
    ∀ᶠ U : ℕ in atTop, (3+bufferLength K P N U)^2 ≤ U := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have h := ev_logpow_rpow_le (lengthFactor K P N ^ 2) 4
    (zero_lt_one : (0:ℝ)<1) one_pos
  filter_upwards [eventually_ge_atTop 2, (tendsto_log_atTop.comp ht).eventually
      (eventually_ge_atTop 1),ht.eventually h] with U hu hl hh
  have he := bufferLength_log hK P N hu hl (by decide : 1 ≤ 8)
  rw [pow_one] at he
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  exact (pow_le_pow_left₀ (by positivity) he 2).trans (by
    rw [mul_pow,← pow_mul]
    simpa using hh)

namespace GibbsLimit

/-- The length of the interval of lags retained, before translation
by its left endpoint. B counts the cost of the new sweeps alone. -/
def cutoff (G : GibbsLimit η β) (K : ℝ) (P U r B : ℕ) :=
  G.margin * (r+1+B*bufferLength K P 11 (U^8)) +
    ⌈32/G.rate * log (U:ℝ)⌉₊

theorem cutoff_far (hU : 1 ≤ U) (hg : G.margin ≤ U)
    (hl : ∀ V ≥ U, (3+bufferLength K P 11 V)^2 ≤ V)
    (hr : r ≤ 2*U^2) (hb : B ≤ U^3) (m : ℤ)
    (hm : G.cutoff K P U r B ≤ m.natAbs) :
    G.margin * (r+(1+B*bufferLength K P 11 (max (U^8) m.natAbs))) ≤ m.natAbs := by
  rw [← add_assoc]
  rcases le_total m.natAbs (U^8) with h|h
  · rw [max_eq_left h]
    exact (Nat.le_add_right _ _).trans hm
  rw [max_eq_right h]
  have h' := hl m.natAbs ((Nat.le_self_pow (by decide : 8 ≠ 0) U).trans h)
  have he : r+1 ≤ 3*U^3 := by
    have h₂ : U^2 ≤ U^3 := Nat.pow_le_pow_right hU (by decide)
    have h₃ : 1 ≤ U^3 := Nat.one_le_pow 3 U hU
    omega
  calc
    _ ≤ U * (3*U^3+U^3*bufferLength K P 11 m.natAbs) := by gcongr
    _ = U^4 * (3+bufferLength K P 11 m.natAbs) := by ring
    _ ≤ _ := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      rw [mul_pow,← pow_mul,sq m.natAbs]
      exact Nat.mul_le_mul h h'

theorem cutoff_exp (hU : 1 ≤ U) (m : ℤ) (hm : G.cutoff K P U r B ≤ m.natAbs) :
    exp (-(G.rate/2 * |(m:ℝ)|)) ≤
      ((U:ℝ)^8)⁻¹ * exp (-(G.rate/4 * |(m:ℝ)|)) := by
  have h₁ : 0 < (U:ℝ) := by exact_mod_cast hU
  have h₂ : 32/G.rate * log (U:ℝ) ≤ |(m:ℝ)| := by
    refine (Nat.le_ceil _).trans ?_
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast le_trans (Nat.le_add_left _ _) hm
  have h₃ := mul_le_mul_of_nonneg_left h₂ G.decay.le
  rw [← mul_assoc,mul_div_cancel₀ _ G.decay.ne'] at h₃
  rw [← exp_log h₁,← exp_nat_mul,← exp_neg,← exp_add,exp_le_exp]
  norm_num
  linarith

end GibbsLimit
end Kpz.ThermalTransport
