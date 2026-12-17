import Kpz.ThermalTransport.FiniteSteps

/-!
# Length of a thermal register buffer

A polynomial prefactor in the register estimate is allowed to depend on
both the auxiliary spin and the number of fresh sites. After summing in
the buffer length, a common multiple of the squared logarithm suffices
for arbitrary inverse-power accuracy throughout a list of sweeps.
-/

noncomputable section
open Filter Real

namespace Kpz.ThermalTransport

/-- An exponential estimate with a polynomial prefactor. The index
starts at zero, so the number of sites is k+1. -/
def BufferDecay (K : ℝ) (P s : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, f k ≤ K * (s + ((k:ℝ)+1))^P *
    exp (-(((k:ℝ)+1) / (K*s^2*log (2*s))))

/-- Number of fresh sites per unit cost, for an error at most U^(-N). -/
def bufferLength (K : ℝ) (P N U : ℕ) :=
  ⌈2*K*((2*P+N+3:ℕ):ℝ) * (log (2*U))^2⌉₊

variable {K : ℝ} {P N s U b : ℕ} {f : ℕ → ℝ}

theorem bufferLength_pos (hK : 0 < K) (P N : ℕ) (hU : 1 ≤ U) :
    0 < bufferLength K P N U := by
  have h : 1 ≤ (U:ℝ) := by exact_mod_cast hU
  have : 0 < log (2*U) := log_pos (by linarith)
  exact Nat.ceil_pos.mpr (by positivity)

theorem bufferLength_bound (hK : 0 < K) (P N U : ℕ) :
    (bufferLength K P N U:ℝ) ≤ 2*K*((2*P+N+3:ℕ):ℝ) * (log (2*U))^2 + 1 :=
  (Nat.ceil_lt_add_one (by positivity)).le

private theorem geometric_denom {a : ℝ} (ha : 0 < a) :
    (1 - exp (-(1/a)))⁻¹ ≤ 1+a := by
  have h₁ := exp_lt_one_iff.mpr (neg_neg_of_pos (one_div_pos.mpr ha))
  rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr h₁),exp_neg]
  have h₂ : (1+a)*(exp (1/a))⁻¹ ≤ a := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    exact le_trans (by field_simp; linarith)
      (mul_le_mul_of_nonneg_left (add_one_le_exp (1/a)) ha.le)
  nlinarith

private theorem geometric_tail {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hf : Summable f) (h : ∀ k : ℕ, f k ≤ C * exp (-(((k:ℝ)+1)/a))) (b : ℕ) :
    ∑' k : ℕ, f (k+b) ≤ C * exp (-(((b:ℝ)+1)/a)) * (1+a) := by
  let r := exp (-(1/a))
  have hr : 0 ≤ r := (exp_pos _).le
  have h₁ : r < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (one_div_pos.mpr ha))
  have h₂ := (summable_geometric_of_lt_one hr h₁).mul_left
    (C * exp (-(((b:ℝ)+1)/a)))
  refine (Summable.tsum_le_tsum (fun k => (h (k+b)).trans ?_)
    ((summable_nat_add_iff b).mpr hf) h₂).trans ?_
  · dsimp [r]
    rw [← exp_nat_mul, mul_assoc, ← exp_add,Nat.cast_add]
    exact le_of_eq (by congr 2; ring)
  · rw [tsum_mul_left, tsum_geometric_of_lt_one hr h₁]
    exact mul_le_mul_of_nonneg_left (geometric_denom ha) (by positivity)

private theorem absorb_polynomial {a x t : ℝ} (ha : 0 < a)
    (hx : 0 ≤ x) (ht : 0 ≤ t) (P : ℕ) :
    (t+x)^P * exp (-(x/(a/2))) ≤
      (t+a)^P * (exp 1 * P.factorial) * exp (-(x/a)) := by
  have hp : 0 < (P.factorial:ℝ) := by positivity
  have h : t+x ≤ (t+a) * (1+x/a) := by
    field_simp
    nlinarith
  have hm := (div_le_iff₀ hp).mp
    (pow_div_factorial_le_exp (1+x/a) (by positivity) P)
  calc
    _ ≤ ((t+a) * (1+x/a))^P * exp (-(x/(a/2))) := by gcongr
    _ ≤ (t+a)^P * (exp (1+x/a) * P.factorial) * exp (-(x/(a/2))) := by
      rw [mul_pow]
      gcongr
    _ = _ := by
      rw [show -(x/(a/2)) = -(x/a) + -(x/a) by ring,exp_add,exp_add,exp_neg]
      field_simp

def bufferConstant (K : ℝ) (P : ℕ) :=
  K * (1+4*K)^P * (exp 1 * P.factorial) * (1+4*K)

private theorem scaled_decay (hK : 0 < K) (hs : 1 ≤ s) (hU : s^2 ≤ U)
    (hd : BufferDecay K P s f) {a : ℝ}
    (he : a = 2*K*s^2 * log (2*U)) (ha : 0 < a) :
    ∀ k : ℕ, f k ≤ K * (s+a)^P * (exp 1 * P.factorial) *
      exp (-(((k:ℝ)+1)/a)) := by
  have h₁ : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have h₂ : (s:ℝ) ≤ U := by
    exact_mod_cast le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) s) hU
  have h₃ : 0 < log (2*s) := log_pos (by linarith)
  have h₄ : K*s^2*log (2*s) ≤ a/2 := by
    rw [he,show 2*K*(s:ℝ)^2 * log (2*U)/2 = K*(s:ℝ)^2 * log (2*U) by ring]
    exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by linarith)) (by positivity)
  intro k
  refine (hd k).trans ?_
  calc
    _ ≤ K * (s+((k:ℝ)+1))^P * exp (-(((k:ℝ)+1)/(a/2))) := by gcongr
    _ ≤ _ := by
      simp only [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [mul_assoc] using
          absorb_polynomial ha (by positivity : 0 ≤ (k:ℝ)+1) (Nat.cast_nonneg s) P)
        hK.le

theorem BufferDecay.summable (hd : BufferDecay K P s f)
    (hK : 0 < K) (hs : 1 ≤ s) (hn : ∀ k, 0 ≤ f k) : Summable f := by
  let a := 2*K*s^2 * log (2*((s^2:ℕ):ℝ))
  have h₁ : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have h₂ : 0 < log (2*((s^2:ℕ):ℝ)) := log_pos (by rw [Nat.cast_pow]; nlinarith)
  have ha : 0 < a := by dsimp [a]; positivity
  have h := scaled_decay hK hs le_rfl hd rfl ha
  let r := exp (-(1/a))
  have hr : 0 ≤ r := (exp_pos _).le
  have h₃ : r < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (one_div_pos.mpr ha))
  apply Summable.of_nonneg_of_le hn _ ((summable_geometric_of_lt_one hr h₃).mul_left
    (K * (s+a)^P * (exp 1 * P.factorial)))
  intro k
  refine (h k).trans ?_
  dsimp [r]
  rw [← exp_nat_mul,show (k:ℝ)* -(1/a) = -((k:ℝ)/a) by ring]
  gcongr
  linarith

theorem BufferDecay.tail (hd : BufferDecay K P s f)
    (hf : Summable f) (hK : 0 < K) (hs : 1 ≤ s) (hU : s^2 ≤ U)
    (hc : bufferConstant K P ≤ U) (hb : s^2 * bufferLength K P N U ≤ b+1) :
    ∑' k : ℕ, f (k+b) ≤ ((U:ℝ)^N)⁻¹ := by
  have h₁ : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have h₂ : (s:ℝ)^2 ≤ U := by exact_mod_cast hU
  have hsu : (s:ℝ) ≤ U := by nlinarith
  have hu : 1 ≤ (U:ℝ) := h₁.trans hsu
  have hlog : 0 < log (2*U) := log_pos (by linarith)
  let a := 2*K*s^2 * log (2*U)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha' : a ≤ 4*K*U^2 := by
    calc
      _ ≤ 2*K*U*(2*U) := by
        dsimp [a]
        have h : log (2*U) ≤ 2*U := (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
        gcongr
      _ = _ := by ring
  have h₃ : s + a ≤ (1+4*K) * (U:ℝ)^2 := by nlinarith
  have h₄ : 1 + a ≤ (1+4*K) * (U:ℝ)^2 := by nlinarith
  let D := 2*P+N+3
  have he : exp (-(((b:ℝ)+1)/a)) ≤ ((U:ℝ)^D)⁻¹ := by
    have h₅ : (s:ℝ)^2 * bufferLength K P N U ≤ (b:ℝ)+1 := by exact_mod_cast hb
    have h₆ : (D:ℝ) * log (U:ℝ) ≤ ((b:ℝ)+1)/a := by
      rw [le_div_iff₀ ha]
      calc
        _ ≤ (D:ℝ) * log (2*U) * a := by gcongr; linarith
        _ = (s:ℝ)^2 * (2*K*(D:ℝ) * (log (2*U))^2) := by dsimp [a]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (sq_nonneg (s:ℝ))).trans h₅
    exact (exp_le_exp.mpr (neg_le_neg h₆)).trans_eq
      (by rw [exp_neg,exp_nat_mul,exp_log (by positivity)])
  have h₇ := geometric_tail ha (by positivity) hf (scaled_decay hK hs hU hd rfl ha) b
  refine h₇.trans ?_
  calc
    _ ≤ K * ((1+4*K) * (U:ℝ)^2)^P * (exp 1 * P.factorial) *
        ((U:ℝ)^D)⁻¹ * ((1+4*K) * (U:ℝ)^2) := by gcongr
    _ = bufferConstant K P * (U:ℝ)^(2*P+2) * ((U:ℝ)^D)⁻¹ := by
      rw [pow_add (U:ℝ) (2*P) 2, pow_mul, mul_pow]
      unfold bufferConstant
      ring
    _ ≤ (U:ℝ) * (U:ℝ)^(2*P+2) * ((U:ℝ)^D)⁻¹ := by gcongr
    _ = _ := by
      rw [show D = 1 + (2*P+2) + N by dsimp [D]; omega,
        pow_add (U:ℝ) (1+(2*P+2)) N, pow_add (U:ℝ) 1 (2*P+2), pow_one]
      field_simp

end Kpz.ThermalTransport
