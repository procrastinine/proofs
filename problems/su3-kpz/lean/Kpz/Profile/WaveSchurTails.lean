module

public import Kpz.Profile.WaveSchurCumulative

/-!
# Integrating the two tail bounds from opposite ends of the lattice
-/

@[expose] public section

noncomputable section

open Real Filter Set Finset
open scoped Topology

namespace Kpz.Profile.Schur

open Axis

namespace Mesh

variable (A : Mesh)


variable {t : ℝ} {i : ℕ} {C : ℝ} {f : ℕ → ℝ}

/-- A bound on the increments to the right gives the same exponential
rate for the remainder. -/
lemma from_right (hc : 0 ≤ C) (hf : Tendsto f atTop (𝓝 0))
    (hd : ∀ j, 0 ≤ A.s j → f j - f (j+1) ≤ A.h*(C*exp (-A.s j)))
    (hi : 0 ≤ A.s i) : f i ≤ 2*C*exp (-A.s i) := by
  have ht : Tendsto (fun j => exp (-A.s j)) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp A.goes_right
  have he := hf.sub (ht.const_mul (2*C))
  rw [mul_zero,sub_zero] at he
  suffices h : f i - 2*C*exp (-A.s i) ≤ 0 from sub_nonpos.mp h
  apply ge_of_tendsto he
  filter_upwards [eventually_ge_atTop i] with j hj
  induction j, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    have hh := A.pos
    have hb : A.h ≤ 1 := by linarith only [A.small]
    have h₁ : 2*exp (-A.h) ≤ 2-A.h := by
      rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
      have hm := mul_le_mul_of_nonneg_left (add_one_le_exp A.h)
        (by linarith only [hb] : 0 ≤ 2-A.h)
      nlinarith only [hb,hh,hm]
    have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hc (exp_pos (-A.s j)).le)
    have hu := hd j (hi.trans (A.increases.monotone hj))
    change f i - _ ≤ f _ - _
    rw [step,neg_add,exp_add]
    linarith only [ih,h₂,hu]

/-- A primitive vanishing at the first site inherits the exponential
bound on the left. -/
lemma from_left (hc : 0 ≤ C) (hf : f 0 = 0)
    (hd : ∀ j, f (j+1) - f j ≤ A.h*(C*exp (A.s j))) (i : ℕ) :
    f i ≤ C*exp (A.s i) := by
  induction i with
  | zero => rw [hf]; positivity
  | succ i ih =>
    have hm := mul_le_mul_of_nonneg_left (add_one_le_exp A.h)
      (mul_nonneg hc (exp_pos (A.s i)).le)
    rw [step,exp_add]
    linarith only [hm,hd i,ih]

theorem right_tail {K : ℝ} (ht : A.TiltBound t K) (hi : 0 ≤ A.s i) :
    1 - A.cdf t i ≤ 2*tailCost K*exp (-A.s i) := by
  have hl := (A.cdf_limit t).const_sub 1
  rw [sub_self] at hl
  apply A.from_right (cost_positive K).le hl _ hi
  intro j hj
  rw [move]
  linarith only [A.mass_bound ht hj]

end Mesh

end Kpz.Profile.Schur
