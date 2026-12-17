import Kpz.ThermalTransport.NearCost

/-!
# Summation over the exterior range

There are order s² possible transmitted lags for each sweep, up to
logarithmic factors. The order 1/s² in the marked register expectation
pays exactly for this range. A second factor of s² is never needed.
-/

noncomputable section
open Matrix Real Kpz.Setting Kpz.ThermalState Kpz.Yangian
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.GibbsLimit
open Auxiliary

variable {d m s t e P U : ℕ} [NeZero d] {η : Bond d} {β K C D θ a b : ℝ}
    (g : GibbsLimit η β) (q : One d)

def lagFactor (K : ℝ) (P U m : ℕ) :=
  2 * ((g.margin:ℝ) * (3 + m*(bufferLength K P 11 (U^8):ℝ)) +
    (⌈32/g.rate * log (U:ℝ)⌉₊:ℝ)) + 1

theorem lagFactor_nonneg (K : ℝ) (P U m : ℕ) : 0 ≤ g.lagFactor K P U m := by
  unfold lagFactor
  positivity

theorem lagFactor_log (hK : 0 < K) (P : ℕ) : LogPower (g.lagFactor K P) := by
  have h₁ := (LogPower.constant (by norm_num : (0:ℝ) ≤ 3)).add
    (LogPower.number.mul (LogPower.buffer hK P))
  have h₂ := ((LogPower.constant (show 0 ≤ 32/g.rate from div_nonneg (by norm_num) g.decay.le)).mul
    LogPower.logarithm).ceiling
  exact ((LogPower.constant (by norm_num : (0:ℝ) ≤ 2)).mul
    (((LogPower.constant (Nat.cast_nonneg _)).mul h₁).add h₂)).add (LogPower.constant zero_le_one)

theorem lagFactor_bound (ht : 1 ≤ t) (ht' : t ≤ s) (K : ℝ) (P U m : ℕ) :
    2*(g.cutoff K P U (2*t^2) (m*s^2):ℝ)+1 ≤ g.lagFactor K P U m * (s:ℝ)^2 := by
  have ht₀ : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have hs : (t:ℝ) ≤ s := by exact_mod_cast ht'
  have h₁ : 1 ≤ (s:ℝ)^2 := one_le_pow₀ (ht₀.trans hs)
  have h₂ : (t:ℝ)^2 ≤ (s:ℝ)^2 := by gcongr
  let L := (bufferLength K P 11 (U^8):ℝ)
  let A := (⌈32/g.rate * log (U:ℝ)⌉₊:ℝ)
  have h₃ : A ≤ A*s^2 := le_mul_of_one_le_right (Nat.cast_nonneg _) h₁
  have h₄ : 2*(t:ℝ)^2+1+m*s^2*L ≤ (3+m*L)*s^2 := by linarith
  unfold cutoff lagFactor
  push_cast
  exact le_trans (by gcongr : _ ≤ 2 * ((g.margin:ℝ)*((3+m*L)*s^2) + A*s^2) + s^2)
    (by unfold L A; ring_nf; exact le_rfl)

def farFactor (D : ℝ) (e U m : ℕ) :=
  2*((blockWidth U:ℝ)+1)*g.scaleCurrent q * (D*(1+(blockWidth U:ℝ)+m)^e) + ‖g.testBond q‖

theorem farFactor_log (hD : 0 ≤ D) (e : ℕ) : LogPower (g.farFactor q D e) := by
  have h₁ := (((LogPower.constant zero_le_one).add LogPower.width).add LogPower.number).pow e
  have h₂ := ((LogPower.constant (by norm_num : (0:ℝ) ≤ 2)).mul
    (LogPower.width.add (LogPower.constant zero_le_one))).mul (LogPower.constant (g.scaleCurrent_nonneg q))
  exact (h₂.mul ((LogPower.constant hD).mul h₁)).add (LogPower.constant (norm_nonneg _))

theorem farFactor_bound (hs : 1 ≤ s) (hs' : s ≤ U) (D : ℝ) (e m : ℕ) :
    (s:ℝ)^2 * g.farCost q m (blockWidth U) s D e (smallError U) ≤ g.farFactor q D e U m := by
  have hs₀ : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hs₁ : (s:ℝ) ≤ U := by exact_mod_cast hs'
  have h₁ : (s:ℝ)^2 ≤ (U:ℝ)^10 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hs₁ 2).trans
      (pow_le_pow_right₀ (hs₀.trans hs₁) (by decide))
  unfold farCost farFactor exteriorCost
  rw [mul_add,← mul_assoc _ (smallError _)]
  refine add_le_add (le_of_eq ?_) (mul_le_of_le_one_left (norm_nonneg _)
    (smallError_mul (hs.trans hs') h₁))
  push_cast
  field_simp

def stackFactor (K : ℝ) (P : ℕ) (C D : ℝ) (e : ℕ) (b : ℝ) (U m : ℕ) :=
  g.nearFactor q C b U m + g.lagFactor K P U m * g.farFactor q D e U m

theorem stackFactor_log (hK : 0 < K) (P : ℕ) (hC : 0 ≤ C) (hD : 0 ≤ D) (e : ℕ) (hb : 0 ≤ b) :
    LogPower (g.stackFactor q K P C D e b) :=
  (g.nearFactor_log q hC hb).add ((g.lagFactor_log hK P).mul (g.farFactor_log q hD e))

theorem stackFactor_bound (K : ℝ) (P e m : ℕ) (hU : 11 ≤ U) (hw : blockWidth U ≤ U)
    (ht : 1 ≤ t) (ht' : t ≤ s) (hs : s ≤ U)
    (hk : ((2:ℝ)^blockWidth U)⁻¹ ≤ smallError U) (hθ : θ^blockWidth U ≤ smallError U)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (ha : 0 ≤ a) (hab : a*s ≤ b) :
    g.stackCost q (blockWidth U) (t^2) (g.cutoff K P U (2*t^2) (m*s^2)) m s C D e θ b
      (smallError U) a ≤ g.stackFactor q K P C D e b U m := by
  refine add_le_add (g.nearCost_le q _ hU hw ht ht' hs hk hθ hC ha hab) ?_
  refine (mul_le_mul_of_nonneg_right (g.lagFactor_bound ht ht' K P U m)
    (g.farCost_nonneg _ _ _ _ hD _ (smallError_nonneg _))).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (g.farFactor_bound q (ht.trans ht') hs _ _ _)
    (g.lagFactor_nonneg _ _ _ _)

end Kpz.ThermalTransport.GibbsLimit
