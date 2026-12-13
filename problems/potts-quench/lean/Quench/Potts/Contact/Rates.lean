module

public import Quench.Potts.Contact.Round
public import Quench.Three.Spin.Ceiling

/-!
# The two rational growth comparisons on geometric scales
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Contact

open Real ThermalTest

variable {a b d r x y : ℝ}

open SpinTorus Three Three.Magnetic FK
open scoped Classical

variable {n m j : ℕ} {α γ δ K U c c₀ p q σ : ℝ} {N : ℕ → ℕ} {f : Colour → ℝ}

local notation "η" => (4/15:ℝ)
local notation "γ₀" => (26/25:ℝ)
local notation "ρ" => (29/30:ℝ)
local notation "κ" => (58/75:ℝ)
local notation "k" => (4/3:ℝ)

theorem backward_base : k^κ ≤ 5/4 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (75:ℕ) ≠ 0)).mp
  rw [← rpow_mul_natCast (by norm_num),show κ*((75:ℕ):ℝ) = ((58:ℕ):ℝ) by norm_num,rpow_natCast]
  norm_num

theorem forward_base : (1.105:ℝ)^2 ≤ k^(7/10:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : (10:ℕ) ≠ 0)).mp
  rw [← rpow_mul_natCast (by norm_num),show (7/10:ℝ)*((10:ℕ):ℝ) = ((7:ℕ):ℝ) by norm_num,
    rpow_natCast]
  norm_num

theorem scale_zero (α : ℝ) : scale α 0 = α := by simp [scale]

theorem scale_nat (α : ℝ) (n : ℕ) : scale α n = α*k^n := by simp [scale]

theorem scale_neg (α : ℝ) (n : ℕ) : scale α (-n) = α/k^n := by
  simp only [scale,zpow_neg,zpow_natCast,div_eq_mul_inv]

theorem scale_small (ha : α ≤ 1) (n : ℕ) : scale α (-n) ≤ 1 := by
  rw [scale_neg,div_le_one (by positivity)]
  exact ha.trans (one_le_pow₀ (by norm_num))

theorem backward_rate (ha : 0 < α) (n : ℕ) :
    (1 / scale α (-n))^κ ≤ (1/α)^κ * (5/4)^n := by
  rw [scale_neg,div_div_eq_mul_div,one_mul,show k^n/α = 1/α * k^n by ring,
    mul_rpow (by positivity) (by positivity),← rpow_natCast_mul (by norm_num),
    mul_comm ((n:ℕ):ℝ),rpow_mul_natCast (by norm_num)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) backward_base n)
    (by positivity)

theorem forward_rate (ha : 0 < α) (n : ℕ) :
    (1.105^2)^n * scale α n^η ≤ (1/α)^(7/10:ℝ) * scale α n^ρ := by
  have h := pow_le_pow_left₀ (by norm_num) forward_base n
  rw [← rpow_mul_natCast (by norm_num),mul_comm (7/10:ℝ),rpow_natCast_mul (by norm_num)] at h
  have hp := scale_pos ha n
  refine (mul_le_mul_of_nonneg_right h (rpow_nonneg hp.le _)).trans_eq ?_
  rw [show ρ = 7/10+η by norm_num,rpow_add hp,← mul_assoc,← mul_rpow (by positivity) hp.le,
    scale_nat,one_div,inv_mul_cancel_left₀ ha.ne']

theorem reach (ha : 0 < α) (ha' : α < 1) (hσ : 1 ≤ σ) :
    ∃ n : ℕ, scale α n < σ ∧ σ ≤ k * scale α n := by
  have ht : Tendsto (fun n : ℕ => scale α n) atTop atTop := by
    simpa only [scale_nat] using (tendsto_pow_atTop_atTop_of_one_lt
      (show (1:ℝ) < k by norm_num)).const_mul_atTop ha
  have hex : ∃ m : ℕ, σ ≤ scale α m := (ht.eventually (eventually_ge_atTop σ)).exists
  have h := Nat.find_spec hex
  cases hn : Nat.find hex with
  | zero =>
    rw [hn,Nat.cast_zero,scale_zero] at h
    exact (ha'.not_ge (hσ.trans h)).elim
  | succ n =>
    refine ⟨n,lt_of_not_ge (Nat.find_min hex (show n < Nat.find hex by omega)),?_⟩
    rw [hn,Nat.cast_succ,consecutive,mul_comm] at h
    exact h

end Quench.Potts.Contact
end
