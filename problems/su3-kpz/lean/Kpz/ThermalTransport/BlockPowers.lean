import Kpz.ThermalTransport.FarCost

/-!
# One loss for the admissible sizes and the resulting paired norm

The same power can be used for the minimum number of sweeps, the two
size separation conditions and the final estimate. The condition for
the interior test is independent of the number of sweeps.
-/

noncomputable section
open Matrix Filter Real Kpz.Setting Kpz.ThermalState Kpz.ThermalCurrent Kpz.Yangian
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.GibbsLimit

variable {d m s t k H U r L : ℕ} [NeZero d] {η : Bond d} {β C D K b : ℝ}

def insideSize (C : ℝ) (p k : ℕ) :=
  C * ((1+k+k+k:ℕ):ℝ)^p * ((k:ℝ)+5)

def outsideSize (D : ℝ) (e k m : ℕ) :=
  D * ((1+k+m:ℕ):ℝ)^e

theorem insideSize_log (hC : 0 ≤ C) (p : ℕ) :
    LogPower fun U _ => insideSize C p (blockWidth U) := by
  have h := (((LogPower.constant zero_le_one).add LogPower.width).add LogPower.width).add
    LogPower.width
  unfold insideSize
  push_cast
  exact ((LogPower.constant hC).mul (h.pow p)).mul
    (LogPower.width.add (LogPower.constant (by norm_num : (0:ℝ) ≤ 5)))

theorem outsideSize_log (hD : 0 ≤ D) (e : ℕ) :
    LogPower fun U m => outsideSize D e (blockWidth U) m := by
  unfold outsideSize
  push_cast
  exact (LogPower.constant hD).mul
    ((((LogPower.constant zero_le_one).add LogPower.width).add LogPower.number).pow e)

theorem insideSize_bound {p : ℕ} {M : ℝ} (hC : 0 ≤ C) (ht : 1 ≤ t)
    (h : insideSize C p k ≤ M) (hh : M*t ≤ s) :
    C * ((1+k+k+k:ℕ):ℝ)^p * sqrt (nearLength (t^2) k+1) ≤ s := by
  refine (mul_le_mul_of_nonneg_left (nearLength_sqrt ht k) (by positivity : 0 ≤ C *
    ((1+k+k+k:ℕ):ℝ)^p)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans hh

private theorem power_mono {p E : ℕ} {a : ℝ} (hl : 1 ≤ log (U:ℝ)) (hm : 1 ≤ m)
    (he : p ≤ E) (ha : a ≤ (log (U:ℝ)*m)^p) :
    a ≤ loss 1 E U * (m:ℝ)^E := by
  rw [loss,one_mul,← mul_pow]
  exact ha.trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hl (by exact_mod_cast hm)) he)

theorem uniform_powers (g : GibbsLimit η β) (q : One d) (hK : 0 < K) (P : ℕ)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (p e : ℕ) (hb : 0 ≤ b) :
    ∃ E : ℕ, ∀ᶠ U : ℕ in atTop,
      (blockWidth U:ℝ) ≤ loss 1 E U ∧
      insideSize C p (blockWidth U) ≤ loss 1 E U ∧
      ∀ m : ℕ, 1 ≤ m → (m:ℝ) ≤ loss 1 E U * (m:ℝ)^E ∧
        outsideSize D e (blockWidth U) m ≤ loss 1 E U * (m:ℝ)^E ∧
        g.stackFactor q K P C D e b U m ≤ loss 1 E U * (m:ℝ)^E := by
  obtain ⟨a,ha⟩ := LogPower.width
  obtain ⟨i,hi⟩ := insideSize_log hC p
  obtain ⟨j,hj⟩ := outsideSize_log hD e
  obtain ⟨k,hk⟩ := g.stackFactor_log q hK P hC hD e hb
  let E := a+i+j+k+1
  refine ⟨E,?_⟩
  filter_upwards [ha,hi,hj,hk,LogPower.log_large 1] with U h₁ h₂ h₃ h₄ hl
  refine ⟨?_,?_,fun m hm => ?_⟩
  · simpa only [Nat.cast_one,one_pow,mul_one] using
      power_mono (E := E) hl le_rfl (by unfold E; omega) (h₁ 1 le_rfl).2
  · simpa only [Nat.cast_one,one_pow,mul_one] using
      power_mono (E := E) hl le_rfl (by unfold E; omega) (h₂ 1 le_rfl).2
  · refine ⟨?_,power_mono hl hm (by unfold E; omega) (h₃ m hm).2,
      power_mono hl hm (by unfold E; omega) (h₄ m hm).2⟩
    exact power_mono hl hm (by unfold E; omega : 1 ≤ E) (by
      rw [pow_one]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) hl)

end Kpz.ThermalTransport.GibbsLimit
