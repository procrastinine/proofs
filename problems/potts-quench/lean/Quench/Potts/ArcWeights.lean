module

public import Quench.Potts.ArcPowers

/-!
# A short-time error with a retained transfer power

The energy gap and the paired transfer use the same ground state.
Their normalized propagations are contractions. For an arc of m
steps, allowing a three-step error in the heat time, we retain the
power m minus a short interval and pay an inverse-time error.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Arc

open Real Cubic

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {l : ℝ} {P : Bulk l}
  {n d m k : ℕ} {t E R : ℝ}

def retained (d m : ℕ) := m - (m/d+6)

def cost (d : ℕ) := (d+1:ℝ) * (d * powerConstant * 28 + 6)

theorem cost_pos (d : ℕ) : 0 < cost d := by
  have := powerConstant_pos
  unfold cost
  positivity

theorem residual_time (hd : 0 < d) (m : ℕ) :
    m ≤ min m (m/d+6) * d := by
  rw [min_mul_of_nonneg _ _ (Nat.zero_le _)]
  refine le_min (Nat.le_mul_of_pos_right _ hd) ?_
  rw [Nat.add_mul,mul_comm (m/d),Nat.mul_comm 6]
  have ha := Nat.div_add_mod m d
  have hb := Nat.mod_lt m hd
  omega

theorem thermal_short (hE : 0 ≤ E) (hy : exp (-E) ≤ R)
    (hk : k ≤ m) (hk' : 6 ≤ k) (ht : |t-m| ≤ 3) :
    |exp (-E)^m - exp (-(t*E))| ≤ R^(m-k) * (6/k) := by
  let a := t - (m-k : ℕ)
  have ha : |a-k| ≤ 3 := by
    rw [show a-k=t-m by unfold a;rw [Nat.cast_sub hk];ring]
    exact ht
  have he : exp (-(t*E)) = exp (-E)^(m-k) * exp (-(a*E)) := by
    rw [← exp_nat_mul,← exp_add]
    unfold a
    congr 1
    ring
  rw [he,show exp (-E)^m = exp (-E)^(m-k)*exp (-E)^k by rw [← pow_add,Nat.sub_add_cancel hk],
    ← mul_sub,abs_mul,abs_of_pos (pow_pos (exp_pos _) _),← exp_nat_mul _ k,mul_neg]
  exact mul_le_mul (pow_le_pow_left₀ (exp_pos _).le hy _)
    (exponential_lag hE hk' ha) (abs_nonneg _)
    (pow_nonneg ((exp_pos _).le.trans hy) _)

theorem arc_bound (D : Calibrated C P) (Ω : Vacuum (finRotate n) C)
    (L : RowLine C (finRotate n)) (hn : 0 < n) (hd : 0 < d)
    (hm : m ≤ n) (ht : 0 ≤ t) (ht' : |t-m| ≤ 3)
    (hx : L.square Ω l ≤ R) (hy : exp (-(L.gap Ω l)) ≤ R) :
    |L.square Ω l ^ m - exp (-(t*L.gap Ω l))| ≤
      cost d / (1+m) * R^(retained d m) := by
  have hE := L.gap_nonneg Ω D.ang D.acute
  have hx' := L.square_nonneg Ω l
  have hR := (exp_pos _).trans_le hy
  let k := min m (m/d+6)
  have hk : k ≤ m := min_le_left _ _
  have he : retained d m = m-k := by unfold k retained; omega
  have hmk : m ≤ k*d := residual_time hd m
  have hc := powerConstant_pos
  by_cases h : 6 ≤ k
  · have hk' : 1 ≤ k := by omega
    have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk')
    have hd' : 0 < (d:ℝ) := by positivity
    have h₀ : 1+(m:ℝ) ≤ (d+1:ℝ)*k := by
      have h₁ : (m:ℝ) ≤ k*(d:ℝ) := by exact_mod_cast hmk
      have h₂ : (1:ℝ) ≤ k := by exact_mod_cast hk'
      linarith
    have h₁ : |L.square Ω l^k - exp (-(L.gap Ω l))^k| ≤ powerConstant * (28/k) := by
      rw [← exp_nat_mul,mul_neg]
      exact (D.power_bound L Ω hn hk').trans
        (mul_le_mul_of_nonneg_left (short_power_cost hk' (hk.trans hm)) hc.le)
    rw [he]
    refine (abs_sub_le _ (exp (-(L.gap Ω l))^m) _).trans
      ((add_le_add ((power_peel hx' (exp_pos _).le hx hy hk hmk).trans
        (mul_le_mul_of_nonneg_left h₁ (by positivity)))
      (thermal_short hE hy hk h ht')).trans ?_)
    calc
      _ = ((d:ℝ)*powerConstant*28+6)/k * R^(m-k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        rw [div_le_div_iff₀ hp (by positivity),cost,mul_assoc ((d:ℝ)+1),mul_left_comm ((d:ℝ)+1)]
        exact mul_le_mul_of_nonneg_left h₀ (by positivity)) (by positivity)
  have hdiv : 6 ≤ m/d+6 := Nat.le_add_left _ _
  have hh : m < 6 := lt_of_not_ge fun hu => h (le_min hu hdiv)
  have h₁ := pow_le_one₀ hx' (L.square_le_one Ω D.ang D.acute) (n := m)
  have h₂ := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hE))
  rw [retained,Nat.sub_eq_zero_of_le (hh.le.trans hdiv),pow_zero,mul_one]
  refine le_trans (b := (1:ℝ)) (abs_le.mpr ⟨by linarith [pow_nonneg hx' m],
    by linarith [exp_pos (-(t*L.gap Ω l))]⟩) ?_
  rw [le_div_iff₀ (by positivity),one_mul,cost]
  have h₃ : (m:ℝ) ≤ 5 := by exact_mod_cast (show m ≤ 5 by omega)
  have h₄ : (1:ℝ) ≤ d := by exact_mod_cast hd
  exact (show (1:ℝ)+m ≤ 6 by linarith).trans
    ((le_add_of_nonneg_left (by positivity)).trans (le_mul_of_one_le_left
      (by positivity) (by linarith)))

end Quench.Potts.Arc
