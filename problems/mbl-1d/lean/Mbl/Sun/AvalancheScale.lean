module

public import Mbl.Sun.AvalancheLoss

/-!
# Couplings arranged in shells

With s arms, shell r contains s spins. Its last spin has dimension at
most D times 2 raised to the power s r. Balancing this dimension cost
against the mean square coupling gives a resolution constant within
that shell. The sum of the square roots of the costs is geometric.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Avalanche

variable {s : ℕ} {D g α q K : ℝ}

def ratio (s : ℕ) (α : ℝ) := Real.sqrt ((2:ℝ)^s) * α

def strength (s : ℕ) (g α : ℝ) (j : ℕ) := (g * α^(j/s + 1))^2

def resolution (s : ℕ) (D g α : ℝ) (j : ℕ) :=
  Real.sqrt Real.pi * g * α^(j/s + 1) /
    (Real.sqrt D * (Real.sqrt ((2:ℝ)^s))^(j/s + 1))

lemma ratio_pos (s : ℕ) (ha : 0 < α) : 0 < ratio s α := by
  unfold ratio
  positivity

lemma ratio_ge (s : ℕ) (ha : 0 ≤ α) : α ≤ ratio s α :=
  le_mul_of_one_le_left ha (Real.one_le_sqrt.mpr (one_le_pow₀ (by norm_num)))

lemma resolution_pos (hD : 0 < D) (hg : 0 < g) (ha : 0 < α) (s j : ℕ) :
    0 < resolution s D g α j := by
  unfold resolution
  positivity

lemma resolution_decreasing (hD : 0 < D) (hg : 0 < g) (ha : 0 < α)
    (hq : ratio s α < 1) (j : ℕ) :
    resolution s D g α (j+1) ≤ resolution s D g α j := by
  have h : j/s + 1 ≤ (j+1)/s + 1 := Nat.succ_le_succ (Nat.div_le_div_right (Nat.le_succ _))
  have h1 := (ratio_ge s ha.le).trans hq.le
  unfold resolution
  exact div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha.le h1 h) (by positivity))
    (by positivity)
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (Real.one_le_sqrt.mpr (one_le_pow₀ (by norm_num))) h)
      (by positivity))

private lemma price_balance {x y d b ρ : ℝ} (hx : 0 < x) (hy : 0 < y) (hρ : 0 ≤ ρ)
    (he : Real.pi * b = x^2) (hd : d ≤ y^2) :
    4 * Real.pi * ρ / (x / y) * b + 4 * d * (ρ * (x / y)) ≤ 8 * ρ * x * y := by
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 4)) (by positivity))).trans_eq ?_
  rw [show 4 * Real.pi * ρ / (x / y) * b = 4 * ρ / (x / y) * (Real.pi * b) by ring, he]
  field_simp
  ring

theorem shell_rate (hs : 0 < s) (hD : 0 < D) (hg : 0 < g) (ha : 0 < α)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (j : ℕ) :
    Path.rate D ρ (strength s g α) (resolution s D g α) j ≤
      8 * Real.sqrt Real.pi * ρ * g * Real.sqrt D * (ratio s α)^(j/s + 1) := by
  let m := j/s + 1
  let x := Real.sqrt Real.pi * g * α^m
  let y := Real.sqrt D * Real.sqrt ((2:ℝ)^s) ^ m
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have he : Real.pi * strength s g α j = x^2 := by
    unfold x strength m
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, mul_assoc]
  have hd : D * 2^(j+1) ≤ y^2 := by
    unfold y
    rw [mul_pow, Real.sq_sqrt hD.le, ← pow_mul, mul_comm m, pow_mul,
      Real.sq_sqrt (by positivity), ← pow_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Nat.lt_mul_div_succ j hs)) hD.le
  refine (price_balance hx hy hρ he hd).trans_eq ?_
  unfold x y m ratio
  rw [mul_pow]
  ring

lemma full_shells (hs : 0 < s) (f : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (s*n), f (j/s)) = (s:ℝ) * ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    refine (Finset.sum_congr rfl (g := fun _ => f n) fun j hj => ?_).trans ?_
    · rw [Nat.mul_add_div hs, Nat.div_eq_of_lt (Finset.mem_range.mp hj), Nat.add_zero]
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma shell_series (hs : 0 < s) {b : ℝ} (hb : 0 ≤ b) (h1 : b < 1) (n : ℕ) :
    (∑ j ∈ Finset.range n, b^(j/s)) ≤ (s:ℝ) / (1-b) := by
  have hm := Finset.range_mono (Nat.le_mul_of_pos_left n hs)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hm (fun _ _ _ => by positivity)).trans ?_
  rw [full_shells hs (fun i => b^i), le_div_iff₀ (by linarith), mul_assoc, geom_sum_mul_neg]
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)).trans_eq
    (mul_one _)

lemma root_shell (hK : 0 ≤ K) (hq : 0 ≤ q) (n : ℕ) :
    Real.sqrt (K * q^n) = Real.sqrt K * Real.sqrt q ^ n := by
  have he : (Real.sqrt q ^ n)^2 = q^n := by
    rw [← pow_mul, mul_comm n, pow_mul, Real.sq_sqrt hq]
  rw [Real.sqrt_mul hK, ← he, Real.sqrt_sq (by positivity)]

theorem shell_series_tail (hs : 0 < s) (hK : 0 ≤ K) (hq : 0 ≤ q) (h1 : q < 1)
    (R n : ℕ) :
    (∑ j ∈ Finset.Ico (s*R) n, Real.sqrt (K * q^(j/s+1))) ≤
      Real.sqrt K * (Real.sqrt q)^(R+1) * ((s:ℝ) / (1-Real.sqrt q)) := by
  have hb : Real.sqrt q < 1 := by nlinarith [Real.sq_sqrt hq]
  rw [Finset.sum_Ico_eq_sum_range]
  have he (j : ℕ) :
      Real.sqrt (K * q^((s*R+j)/s + 1)) =
      Real.sqrt K * Real.sqrt q ^ (R+1) * Real.sqrt q ^ (j/s) := by
    rw [root_shell hK hq, Nat.mul_add_div hs, show R + j/s + 1 = R+1+j/s by omega,
      pow_add _ (R+1), mul_assoc]
  simp_rw [he]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (shell_series hs (Real.sqrt_nonneg q) hb _) (by positivity)

lemma tail_constant (hK : 0 ≤ K) (hq : 0 ≤ q) (s R : ℕ) :
    2 * (Real.sqrt K * Real.sqrt q ^ (R+1) * ((s:ℝ) / (1-Real.sqrt q)))^2 =
      2 * K * (s:ℝ)^2 * q^(R+1) / (1-Real.sqrt q)^2 := by
  rw [mul_pow, mul_pow, Real.sq_sqrt hK, ← pow_mul, mul_comm (R+1), pow_mul,
    Real.sq_sqrt hq, div_pow]
  ring

end Mbl.Sun.Avalanche
