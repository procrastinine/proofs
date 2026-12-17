import Kpz.Defs

/-!
# Scales for the multiscale finite-wave estimate

A row of size s used n times costs n s². We choose the observation
time by equating this total cost with the time multiplied by the
norm remaining after all the averages.
-/

noncomputable section

namespace Kpz.ThermalTransport.WaveScales

def rows (a M r : ℕ) : List (ℕ × ℕ) :=
  (List.range M).map fun i => (r ^ ((a+2)*(i+2)), r ^ (2*a+1))

def chargePower (a M : ℕ) := (2*a+1) + (a+2)*(M+1)*2

def gain (a M : ℕ) := a * (M-1)

def duration (a M : ℕ) := chargePower a M + gain a M

theorem duration_pos (a M : ℕ) : 0 < duration a M := by
  unfold duration chargePower
  omega

theorem valid (a M : ℕ) {r : ℕ} (hr : 1 ≤ r) : Valid (rows a M r) := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  exact ⟨one_le_pow₀ hr,one_le_pow₀ hr⟩

theorem price (a M : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    cost (rows a M r) ≤ M * r^(chargePower a M) := by
  unfold cost rows
  rw [List.map_map]
  refine (List.sum_le_length_nsmul _ (r^(chargePower a M)) ?_).trans_eq ?_
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have he : i+2 ≤ M+1 := by
      have := List.mem_range.mp hi
      omega
    change r^(2*a+1) * (r^((a+2)*(i+2)))^2 ≤ _
    rw [← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right hr
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)) _
  · rw [List.length_map,List.length_range,smul_eq_mul]

theorem price_real (a M : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (cost (rows a M r):ℝ) ≤ (M:ℝ) * (r:ℝ)^(chargePower a M) := by
  exact_mod_cast price a M hr

theorem balance (a M : ℕ) {r : ℕ} (hr : 1 ≤ r) (D : ℝ) :
    (r:ℝ)^duration a M * (D / (r:ℝ)^gain a M) = D * (r:ℝ)^chargePower a M := by
  have h : 0 < (r:ℝ) := by exact_mod_cast hr
  unfold duration
  rw [pow_add, mul_assoc, mul_div_cancel₀ _ (by positivity), mul_comm]

theorem scale_ratio (a M : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ((r:ℝ)^chargePower a M / (r:ℝ)^duration a M)^2 = ((r:ℝ)^(2*gain a M))⁻¹ := by
  have h : 0 < (r:ℝ) := by exact_mod_cast hr
  unfold duration
  rw [pow_add,← div_div,div_self (by positivity),one_div,inv_pow,mul_comm 2, pow_mul]

/-- Equal choices of the two integer parameters suffice for every
target exponent strictly below two thirds. -/
theorem exponent {p : ℝ} (hp : p < 2/3) :
    ∃ n : ℕ, 1 ≤ n ∧ (duration n n : ℝ)*p ≤ (2*gain n n : ℕ) := by
  have hx : 0 < 2-3*p := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (12 / (2-3*p)))
  obtain ⟨hn₁,hn₂⟩ := max_lt_iff.mp hn
  have ht : 1 ≤ n := by exact_mod_cast hn₁.le
  have he := (div_lt_iff₀ hx).mp hn₂
  refine ⟨n,ht,?_⟩
  unfold duration chargePower gain
  push_cast [Nat.cast_sub ht]
  nlinarith [mul_lt_mul_of_pos_left he (zero_lt_one.trans hn₁),
    mul_le_mul_of_nonneg_left hp.le (show 0 ≤ 7*(n:ℝ)+5 by positivity)]

end Kpz.ThermalTransport.WaveScales
