module

public import Squeezing.GraphEnergyRegular

@[expose] public section

/-!
# XXZ interactions with a common stochastic profile

For a common nonnegative profile the gap and norm estimates apply at
the largest coupling. The additive cost depends on the profile through
one number, the sum of squared transition probabilities over all sites.
-/

noncomputable section
namespace Squeezing.GraphEnergy
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open scoped InnerProductSpace

variable {N : ℕ} {P T : Mat N} {a b c J Jz : ℝ}

def residual (P : Mat N) (J : ℝ) : Mat N := J • (P-uniform N)

def xxzCost (P : Mat N) (J Jz : ℝ) :=
  cost (residual P J) (residual P J) (residual P Jz)

theorem Bounded.mono (h : Bounded T a) (hab : a ≤ b) : Bounded T b :=
  ⟨h.1.mono hab,h.2.mono hab⟩

theorem Bounded.scale (h : Bounded T a) (hb : 0 ≤ b) : Bounded (b • T) (b*a) := by
  refine ⟨h.1.scale hb,?_⟩
  rw [←smul_neg]
  exact h.2.scale hb

theorem Regular.residual_upper (h : Regular P c) (hn : 0 < N) (hc : c ≤ 1)
    (ha : 0 ≤ a) (hJ : a ≤ J) : Upper (residual P a) (J-J*c) := by
  rw [show J-J*c = J*(1-c) by ring]
  exact ((h.gap hn hc).scale ha).mono (mul_le_mul_of_nonneg_right hJ (sub_nonneg.mpr hc))

theorem Regular.residual_bounded (h : Regular P c) (hn : 0 < N) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (ha : 0 ≤ a) (hJ : a ≤ J) : Bounded (residual P a) J :=
  ((h.bounds hn hc hc').scale ha).mono ((mul_one _).le.trans hJ)

theorem Regular.residual_frob (h : Regular P c) (hn : 0 < N) (hc : c ≤ 1) (a : ℝ) :
    frob (residual P a) = a^2 * (frob P-1) := by
  have hh := (h.gap hn hc).restore_frob hn
  rw [add_sub_cancel] at hh
  rw [residual,frob_scale]
  exact congrArg (a^2 * ·) (by linarith only [hh])

theorem Regular.residual_diag (h : Regular P c) (hn : 0 < N) (ha : 0 ≤ a) :
    diag (residual P a) = a := by
  rw [residual,diag_scale _ ha,diag]
  have hh : ∑ i, |(P-uniform N) i i| = 1 := by
    rw [←uniform_trace hn,Matrix.trace]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.sub_apply,h.hollow,zero_sub,abs_neg,Matrix.diag_apply,
      abs_of_nonneg (uniform_psd hn).diag_nonneg]
  rw [hh,mul_one]

theorem Regular.cost_formula (h : Regular P c) (hn : 0 < N) (hc : c ≤ 1)
    (hJ : 0 ≤ J) (hz : 0 ≤ Jz) :
    xxzCost P J Jz = 1+(2*J^2+Jz^2)*(frob P-1)+(2*J+Jz) := by
  rw [xxzCost,cost,h.residual_frob hn hc,h.residual_frob hn hc,
    h.residual_diag hn hJ,h.residual_diag hn hz]
  ring

theorem Regular.cost_bound (h : Regular P c) (hn : 0 < N) (hc : c ≤ 1)
    (hJ : 0 ≤ J) (hz : 0 ≤ Jz) (hz' : Jz ≤ J) :
    xxzCost P J Jz ≤ 1+3*J^2*frob P+3*J := by
  rw [h.cost_formula hn hc hJ hz]
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz hz' 2)
    (frob_nonneg P),hz',sq_nonneg J,sq_nonneg Jz]

theorem xxzCost_pos (P : Mat N) (J Jz : ℝ) : 0 < xxzCost P J Jz := cost_pos _ _ _

end Squeezing.GraphEnergy
