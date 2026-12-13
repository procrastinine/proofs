module

public import Squeezing.GraphEnergyProjector

@[expose] public section

/-!
# Control by the total-spin deficit

A one-sided spectral bound b on the nonuniform modes gives coefficient b
on the spin deficit. In the additive error the coefficient on the sum
of squared entries is its reciprocal. This leaves the spectral gap
between the uniform and nonuniform modes available for coercivity.
-/

noncomputable section
namespace Squeezing.GraphEnergy
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open scoped InnerProductSpace

open CollectiveTraces QuarticThermal

variable {N : ℕ} {x y z : Mat N} {b : ℝ}

theorem Upper.uniform_cost (h : Upper x b) (hn : 0 < N) :
    frob (uniform N + x) + diag (uniform N + x)/2 ≤ 3/2+frob x+diag x/2 := by
  rw [h.restore_frob hn]
  linarith only [restore_diag hn x]

theorem unit_upper (hn : 0 < N) (hx : Upper x 1) (hy : Upper y 1) (hz : Upper z 1)
    (v : Space N) :
    expval (V x y z) v ≤ expval (deficit N) v +
      (4+(frob x+frob y+frob z)+(diag x+diag y+diag z)/2)*‖v‖^2 := by
  have hh := spectral_bound ((uniform_symm N).add hx.symm) ((uniform_symm N).add hy.symm)
    ((uniform_symm N).add hz.symm) (hx.restore hn) (hy.restore hn) (hz.restore hn) v
  rw [V_add,form_add] at hh
  rw [deficit_form hn]
  have he := add_le_add (add_le_add (hx.uniform_cost hn) (hy.uniform_cost hn))
    (hz.uniform_cost hn)
  linarith only [hh,mul_le_mul_of_nonneg_right he (sq_nonneg ‖v‖)]

theorem frob_scale (T : Mat N) (b : ℝ) : frob (b • T) = b^2 * frob T := by
  simp only [frob,Matrix.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

theorem diag_scale (T : Mat N) {b : ℝ} (hb : 0 ≤ b) : diag (b • T) = b * diag T := by
  simp only [diag,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hb,Finset.mul_sum]

theorem upper_explicit (hn : 0 < N) (hb : 0 < b)
    (hx : Upper x b) (hy : Upper y b) (hz : Upper z b) (v : Space N) :
    expval (V x y z) v ≤ b * expval (deficit N) v +
      (4*b+b⁻¹*(frob x+frob y+frob z)+(diag x+diag y+diag z)/2)*‖v‖^2 := by
  have hh := unit_upper hn (hx.scale_to_one hb) (hy.scale_to_one hb) (hz.scale_to_one hb) v
  rw [V_scale,expval_rsmul,frob_scale,frob_scale,frob_scale,diag_scale _ (inv_pos.mpr hb).le,
    diag_scale _ (inv_pos.mpr hb).le,diag_scale _ (inv_pos.mpr hb).le] at hh
  have he := mul_le_mul_of_nonneg_left hh hb.le
  rw [←mul_assoc,mul_inv_cancel₀ hb.ne',one_mul] at he
  refine he.trans_eq ?_
  field_simp

def penalty (b : ℝ) := max (4*b) (max b⁻¹ (1/2))

theorem penalty_pos (b : ℝ) : 0 < penalty b :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2)
    ((le_max_right _ _).trans (le_max_right _ _))

theorem penalty_bound (b : ℝ) (x y z : Mat N) :
    4*b+b⁻¹*(frob x+frob y+frob z)+(diag x+diag y+diag z)/2 ≤ penalty b * cost x y z := by
  have hc : 4*b ≤ penalty b := le_max_left _ _
  have hf : b⁻¹ ≤ penalty b := (le_max_left _ _).trans (le_max_right _ _)
  have hd : 1/2 ≤ penalty b := (le_max_right _ _).trans (le_max_right _ _)
  have hf' := mul_le_mul_of_nonneg_right hf
    (add_nonneg (add_nonneg (frob_nonneg x) (frob_nonneg y)) (frob_nonneg z))
  have hd' := mul_le_mul_of_nonneg_right hd
    (add_nonneg (add_nonneg (diag_nonneg x) (diag_nonneg y)) (diag_nonneg z))
  unfold cost
  linarith only [hc,hf',hd']

theorem upper (hn : 0 < N) (hb : 0 < b)
    (hx : Upper x b) (hy : Upper y b) (hz : Upper z b) (v : Space N) :
    expval (V x y z) v ≤ b * expval (deficit N) v + penalty b * cost x y z * ‖v‖^2 :=
  (upper_explicit hn hb hx hy hz v).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (penalty_bound b x y z) (sq_nonneg _)))

theorem cost_neg (x y z : Mat N) : cost (-x) (-y) (-z) = cost x y z := by
  simp only [cost,diag,frob,Matrix.neg_apply,abs_neg,neg_sq]

theorem absolute (hn : 0 < N) (hb : 0 < b)
    (hx : Bounded x b) (hy : Bounded y b) (hz : Bounded z b) (v : Space N) :
    |expval (V x y z) v| ≤ b * expval (deficit N) v + penalty b * cost x y z * ‖v‖^2 := by
  have hh := upper hn hb hx.2 hy.2 hz.2 v
  rw [V_neg,eval_neg,cost_neg] at hh
  exact abs_le.mpr ⟨neg_le.mp hh,upper hn hb hx.1 hy.1 hz.1 v⟩

end Squeezing.GraphEnergy
