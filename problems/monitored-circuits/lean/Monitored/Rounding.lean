module

public import Monitored.Likelihood

/-!
# Rounding the gate and measurement counts on a self-dual line
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Row

namespace Cylinder

open Filter Topology

def gateBudget (g : ℝ) (n : ℕ) := ⌊g * n⌋₊
def keptBudget (p : ℝ) (n : ℕ) := n - ⌊p * n⌋₊
def gateProb (g : ℝ) (n : ℕ) := 1 - (1 - 1/(n:ℝ))^(gateBudget g n)
def keptProb (p : ℝ) (n : ℕ) := (keptBudget p n:ℝ) / n

variable {g p : ℝ} {n : ℕ}

theorem rounded_measurements (hp : 0 ≤ p) (hp' : p ≤ 1) (hn : 0 < n) :
    |keptProb p n - (1 - p)| ≤ 1 / (n:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hl := Nat.floor_le (show 0 ≤ p*n by positivity)
  have hu := Nat.lt_floor_add_one (p*n)
  have hm : ⌊p*(n:ℝ)⌋₊ ≤ n := by
    exact_mod_cast hl.trans (mul_le_of_le_one_left hn'.le hp')
  rw [keptProb,keptBudget,Nat.cast_sub hm,abs_le]
  rw [mul_comm p] at hl hu
  constructor <;> field_simp <;> linarith

theorem geometric_upper (x : ℝ) (hx : x ≤ 1) (k : ℕ) :
    (1-x)^k ≤ exp (-(k:ℝ)*x) := by
  rw [neg_mul,← mul_neg,exp_nat_mul]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hx) (by linarith [add_one_le_exp (-x)]) k

theorem geometric_lower (hn : (1:ℝ) < n) (k : ℕ) :
    exp (-(k:ℝ)/(n-1)) ≤ (1-1/(n:ℝ))^k := by
  have hn' : (0:ℝ) < n := by linarith
  have hn'' := sub_pos.mpr hn
  rw [show -(k:ℝ)/(n-1) = (k:ℝ) * (-(1/(n-1:ℝ))) by ring, exp_nat_mul]
  apply pow_le_pow_left₀ (exp_pos _).le
  rw [exp_neg]
  apply le_trans (inv_anti₀ (by positivity : (0:ℝ) < 1/(n-1:ℝ)+1)
    (add_one_le_exp _))
  apply le_of_eq
  field_simp
  ring

theorem exp_dist (x y : ℝ) (hy : y ≤ 0) :
    exp y - exp x ≤ |y-x| := by
  have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp (x-y)) (exp_pos y).le
  rw [← exp_add,add_sub_cancel] at h1
  have h2 := mul_le_mul_of_nonneg_left (le_abs_self (y-x)) (exp_pos y).le
  have h3 := mul_le_of_le_one_left (abs_nonneg (y-x)) (exp_le_one_iff.mpr hy)
  linarith only [h1,h2,h3]

theorem rounded_gates (hg : 0 ≤ g) (hn : 2 ≤ n) :
    |gateProb g n - (1 - exp (-g))| ≤ (2*g+1) / (n:ℝ) := by
  have hh : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  have hn'' : (0:ℝ) < n - 1 := by linarith
  let k := gateBudget g n
  have hl : (k:ℝ) ≤ g*n := Nat.floor_le (by positivity)
  have hu : g*n < (k:ℝ)+1 := Nat.lt_floor_add_one (g*n)
  have ha := geometric_upper (1/(n:ℝ)) (by rw [div_le_iff₀ hn']; linarith) k
  have hb := geometric_lower (by linarith : (1:ℝ) < n) k
  have h1 := exp_dist (-(k:ℝ)/(n-1)) (-g) (by linarith)
  have h2 := exp_dist (-g) (-(k:ℝ)*(1/n)) (by
    rw [neg_mul]
    exact neg_nonpos.mpr (by positivity))
  have hc : |-(k:ℝ)*(1/n) - -g| ≤ (2*g+1)/n := by
    rw [abs_le]
    constructor <;> field_simp <;> linarith
  have hd : |-g - -(k:ℝ)/(n-1)| ≤ (2*g+1)/n := by
    rw [abs_le]
    have hh' := mul_le_mul_of_nonneg_left hh hg
    have hl' := mul_le_mul_of_nonneg_right hl hn'.le
    have hu' := mul_lt_mul_of_pos_right hu hn'
    constructor <;> field_simp <;> nlinarith
  change |1 - (1-1/(n:ℝ))^k - (1-exp (-g))| ≤ _
  rw [abs_le]
  constructor <;> linarith

/-- The same relative control is available for the reverse comparison. -/
theorem small_shift {b D p q : ℝ} (hb : 0 < b) (hD : 0 ≤ D)
    (hp : 2*b ≤ p) (hp' : 2*b ≤ 1-p) (hn : 0 < n)
    (hs : D/(n:ℝ) ≤ b) (hq : |q-p| ≤ D/(n:ℝ)) :
    Shift p q (D/b/n) ∧ Shift q p (D/b/n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hx := abs_le.mp (hq.trans hs)
  have h (x y : ℝ) (hy : b ≤ y) (hxy : |x-y| ≤ D/(n:ℝ)) :
      |x/y - 1| ≤ D/b/n := by
    have hy' := hb.trans_le hy
    rw [show x/y - 1 = (x-y)/y by rw [sub_div, div_self hy'.ne'],abs_div,abs_of_pos hy']
    calc
      _ ≤ (D/n) / b := div_le_div₀ (by positivity) hxy hb hy
      _ = _ := by ring
  have hq' : |(1-q) - (1-p)| ≤ D/(n:ℝ) := by
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact hq
  exact ⟨⟨by linarith,by linarith,by linarith,by linarith,h _ _ (by linarith) hq,
    h _ _ (by linarith) hq'⟩,⟨by linarith,by linarith,by linarith,by linarith,
    h _ _ (by linarith) ((abs_sub_comm p q).trans_le hq),
    h _ _ (by linarith) ((abs_sub_comm _ _).trans_le hq')⟩⟩

structure Close (p r q s u : ℝ) : Prop where
  gates : Shift p q u
  wires : Shift r s u
  gates_rev : Shift q p u
  wires_rev : Shift s r u

theorem rounded_line (hg : 0 < g) :
    ∃ D : ℝ, ∀ᶠ n : ℕ in atTop, Close (1-exp (-g)) (exp (-g)) (gateProb g n)
        (keptProb (1-exp (-g)) n) (D/n) := by
  have hv : exp (-g) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hg)
  have hp := exp_pos (-g)
  let b := min (exp (-g)) (1-exp (-g))/2
  have hb : 0 < b := by dsimp [b]; exact half_pos (lt_min hp (sub_pos.mpr hv))
  let C := 2*g+1
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have hl : 2*b ≤ exp (-g) := by dsimp [b]; rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]; exact min_le_left _ _
  have hr : 2*b ≤ 1-exp (-g) := by dsimp [b]; rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]; exact min_le_right _ _
  refine ⟨C/b,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (C/b))] with n hn hd
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs : C/(n:ℝ) ≤ b := (div_le_iff₀ hn').mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ hb).mp hd)
  obtain ⟨h₁,h₂⟩ := small_shift hb hc hr (by linarith) (by omega : 0 < n)
    hs (rounded_gates hg.le hn)
  have hm := rounded_measurements (sub_nonneg.mpr hv.le)
    (by linarith : 1-exp (-g) ≤ 1) (by omega : 0 < n)
  rw [sub_sub_cancel] at hm
  obtain ⟨h₃,h₄⟩ := small_shift hb hc hl hr (by omega : 0 < n)
    hs (hm.trans (div_le_div_of_nonneg_right (by dsimp [C];linarith) hn'.le))
  exact ⟨h₁,h₃,h₂,h₄⟩

end Cylinder

end Monitored.Row
