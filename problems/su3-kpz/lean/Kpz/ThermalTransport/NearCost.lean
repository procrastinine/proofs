import Kpz.ThermalTransport.MarkedScale

/-!
# Removing the support length from the near estimate

The zeroth-order term is small even after adding all the bonds
absolutely. The first-order correction contains the square root of
the support length. It is paid for by the small end cost of the train.
-/

noncomputable section
open Matrix Real Kpz.Setting Kpz.ThermalState Kpz.Yangian
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.GibbsLimit
open Auxiliary

variable {d m s t k H U r L : ℕ} [NeZero d] {η : Bond d} {β C θ a b : ℝ}

theorem nearLength_le (hU : 11 ≤ U) (ht : t ≤ U) (hk : k ≤ U) :
    nearLength (t^2) k+1 ≤ U^3 := by
  have he : nearLength (t^2) k+1 = 4*t^2 + 3*k + 4 := by
    unfold nearLength nearRadius
    omega
  rw [he]
  have hu : 1 ≤ U := by omega
  have h₁ : U ≤ U^2 := Nat.le_self_pow (by decide) _
  have h₂ : t^2 ≤ U^2 := Nat.pow_le_pow_left ht _
  exact le_trans (by omega : _ ≤ 11*U^2) ((Nat.mul_le_mul_right (U^2) hU).trans_eq (by ring))

theorem nearLength_sqrt (ht : 1 ≤ t) (k : ℕ) :
    sqrt ((nearLength (t^2) k:ℝ)+1) ≤ ((k:ℝ)+5)*t := by
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have ht'' : 1 ≤ (t:ℝ)^2 := one_le_pow₀ ht'
  rw [sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  unfold nearLength nearRadius
  push_cast
  calc
    _ ≤ (3*(k:ℝ)+8)*t^2 := by nlinarith [mul_le_mul_of_nonneg_left ht'' (Nat.cast_nonneg (α := ℝ) k)]
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) (sq_nonneg _)

theorem near_count (H J k : ℕ) :
    2*((min H (nearRadius J k):ℕ):ℝ)+1 ≤ (nearLength J k:ℝ)+1 := by
  unfold nearLength
  exact_mod_cast (by omega : 2*min H (nearRadius J k)+1 ≤ 2*nearRadius J k+k+1+1)

theorem smallError_mul (hU : 1 ≤ U) {x : ℝ} (hx : x ≤ (U:ℝ)^10) :
    x * smallError U ≤ 1 := by
  have hu : 1 ≤ (U:ℝ) := by exact_mod_cast hU
  rw [smallError,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
  exact hx

theorem smallError_near (hU : 1 ≤ U)
    (hL : 2*(L:ℝ)+1 ≤ (r:ℝ)+1) (hr : (r:ℝ)+1 ≤ (U:ℝ)^3) :
    (2*(L:ℝ)+1)*smallError U ≤ 1 :=
  smallError_mul hU (hL.trans (hr.trans (pow_le_pow_right₀ (by exact_mod_cast hU) (by decide))))

theorem truncation_near (hU : 1 ≤ U)
    (hL : 2*(L:ℝ)+1 ≤ (r:ℝ)+1) (hr : (r:ℝ)+1 ≤ (U:ℝ)^3)
    (hk : ((2:ℝ)^k)⁻¹ ≤ smallError U) :
    (2*(L:ℝ)+1)*(((r:ℝ)+1)^2 / 2^k) ≤ 1 := by
  rw [div_eq_mul_inv,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left hk (by positivity)).trans (smallError_mul hU ?_)
  calc
    _ ≤ (U:ℝ)^3 * ((U:ℝ)^3)^2 :=
      mul_le_mul (hL.trans hr) (pow_le_pow_left₀ (by positivity) hr _) (by positivity) (by positivity)
    _ = (U:ℝ)^9 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast hU) (by decide)

variable (g : GibbsLimit η β) (q : One d)

def interiorFactor (C b : ℝ) :=
  g.scaleCurrent q * (exp (trainRate η (β/2)*b) * (C*2 + ‖η.jcur2 q‖))

theorem interiorFactor_nonneg (hC : 0 ≤ C) (b : ℝ) :
    0 ≤ g.interiorFactor q C b :=
  mul_nonneg (g.scaleCurrent_nonneg _) (by positivity)

theorem interiorCost_le (hU : 1 ≤ U)
    (hL : 2*(L:ℝ)+1 ≤ (r:ℝ)+1) (hr : (r:ℝ)+1 ≤ (U:ℝ)^3)
    (hk : ((2:ℝ)^k)⁻¹ ≤ smallError U) (hθ : θ^k ≤ smallError U) (hC : 0 ≤ C) (b : ℝ) :
    (2*(L:ℝ)+1)*g.interiorCost q k r C θ b (smallError U) ≤ g.interiorFactor q C b := by
  have h₁ := smallError_near hU hL hr
  have h₂ := (mul_le_mul_of_nonneg_left hθ (by positivity : 0 ≤ 2*(L:ℝ)+1)).trans h₁
  have h₃ := truncation_near hU hL hr hk
  unfold interiorCost interiorFactor
  rw [mul_left_comm _ (g.scaleCurrent _),mul_left_comm _ (exp _),mul_add,
    mul_left_comm _ C,mul_add (2*(L:ℝ)+1),← mul_assoc _ (smallError U)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (by linarith) hC) ?_) (exp_pos _).le)
      (g.scaleCurrent_nonneg _)
  exact mul_le_of_le_one_left (norm_nonneg _) h₁


def nearFactor (C b : ℝ) (U m : ℕ) :=
  2*((blockWidth U:ℝ)+1)*(correctionBound η (β/2)^4 *
    (g.interiorFactor q C b + incomingFactor η β b * b * g.bandConstant q *
      ((blockWidth U:ℝ)+5) * m)) + ‖g.testBond q‖

theorem nearFactor_log (hC : 0 ≤ C) (hb : 0 ≤ b) : LogPower (g.nearFactor q C b) := by
  have hc := LogPower.constant
    (mul_nonneg (mul_nonneg (incomingFactor_nonneg η β b) hb) (g.bandConstant_nonneg q))
  have h₁ := (hc.mul (LogPower.width.add (LogPower.constant (by norm_num : (0:ℝ) ≤ 5)))).mul
    LogPower.number
  have h₂ := (LogPower.constant (show 0 ≤ correctionBound η (β/2)^4 by positivity)).mul
    ((LogPower.constant (g.interiorFactor_nonneg q hC b)).add h₁)
  exact (((LogPower.constant (by norm_num : (0:ℝ) ≤ 2)).mul
    (LogPower.width.add (LogPower.constant zero_le_one))).mul h₂).add
      (LogPower.constant (norm_nonneg _))

theorem nearCost_le (H : ℕ) (hU : 11 ≤ U) (hw : blockWidth U ≤ U)
    (ht : 1 ≤ t) (ht' : t ≤ s) (hs : s ≤ U)
    (hk : ((2:ℝ)^blockWidth U)⁻¹ ≤ smallError U) (hθ : θ^blockWidth U ≤ smallError U)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hab : a*s ≤ b) :
    g.nearCost q (blockWidth U) (nearLength (t^2) (blockWidth U))
      (min H (nearRadius (t^2) (blockWidth U))) C θ b (smallError U) (m*a) ≤
      g.nearFactor q C b U m := by
  let r := nearLength (t^2) (blockWidth U)
  let L := min H (nearRadius (t^2) (blockWidth U))
  have hL := near_count H (t^2) (blockWidth U)
  have hr : (r:ℝ)+1 ≤ (U:ℝ)^3 := by exact_mod_cast nearLength_le hU (ht'.trans hs) hw
  have ht'' : a*t ≤ b := (mul_le_mul_of_nonneg_left (by exact_mod_cast ht') ha).trans hab
  have hq := g.bandConstant_nonneg q
  have hi := incomingFactor_nonneg η β b
  have he : incomingFactor η β b * (m*a) * (g.bandConstant q * sqrt (2*(L:ℝ)+1)) ≤
      incomingFactor η β b * b * g.bandConstant q * ((blockWidth U:ℝ)+5) * m := by
    calc
      _ ≤ incomingFactor η β b * (m*a) * (g.bandConstant q * (((blockWidth U:ℝ)+5)*t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((sqrt_le_sqrt hL).trans (nearLength_sqrt ht _)) hq) (by positivity)
      _ = incomingFactor η β b * (a*t) * g.bandConstant q * ((blockWidth U:ℝ)+5) * m := by ring
      _ ≤ _ := by gcongr
  refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
    (g.interiorCost_le q (by omega) hL hr hk hθ hC b) he) (by positivity)) (by positivity)) ?_
  rw [mul_left_comm,← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _) (smallError_near (by omega) hL hr)

end Kpz.ThermalTransport.GibbsLimit
