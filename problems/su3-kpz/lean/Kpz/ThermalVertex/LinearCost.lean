import Kpz.ThermalVertex.LinearIdentity
import Kpz.ThermalCurrent.LaxChange

/-!
# Linear approximation in operator norm

The expansion of the gate controls the effect of conjugation on
every matrix. For a spin, the exact charge identity removes the
extra factor of the auxiliary size, both at first order and in
the quadratic error.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {A : Rep G α} {V : Rep G (Fin d)} {u t b δ : ℝ} {R : Gate α d}

/-- Fixed physical cost of a spin direction. -/
def direction (V : Rep G (Fin d)) (v : Fin N → ℝ) :=
  (∑ a, ‖(v a:ℂ)‖) * scale V

theorem direction_nonneg (V : Rep G (Fin d)) (v : Fin N → ℝ) : 0 ≤ direction V v :=
  mul_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (scale_nonneg _)

theorem direction_bound (V : Rep G (Fin d)) (v : Fin N → ℝ)
    (ht : 0 ≤ t) (hA : ∀ a, ‖A.T a‖ ≤ t) :
    ‖adM (auxHom α (Fin d) (A.act v)) (pairX A V)‖ ≤ direction V v * t := by
  rw [antisymm,norm_neg,act_aux,map_sum,direction,mul_assoc,Finset.sum_mul]
  refine norm_sum_le_of_le _ fun a _ => ?_
  rw [map_smul,norm_smul,left_coupling]
  exact mul_le_mul_of_nonneg_left (scale_bound _ _ _ ht hA) (norm_nonneg _)

theorem linear_norm (V : Rep G (Fin d)) (u : ℝ) (v : Fin N → ℝ)
    (ht : 0 ≤ t) (hA : ∀ a, ‖A.T a‖ ≤ t) (i : Fin n) :
    ‖linear A V u v i‖ ≤ t / |u| * direction V v := by
  refine (norm_vertex i _).trans ?_
  rw [norm_smul,norm_div,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (direction_bound V v ht hA) (by positivity)).trans_eq (by ring)

theorem scalar_sub_left (X Y : Mat α) (z : ℂ) :
    adM (X - z • (1 : Mat α)) Y = adM X Y := by
  rw [antisymm,scalar_sub,← antisymm]

variable [NeZero d] [Nonempty α]

theorem delta_bound {z : ℂ} (hz : ‖R.R - z • (1 : PairM α (Fin d))‖ ≤ δ)
    (i : Fin n) (M : Joint α d n) :
    ‖vertexDelta R i M‖ ≤ 2 * δ * ‖M‖ := by
  have hi := (norm_vertex i _).trans hz
  rw [map_sub,map_smul,map_one] at hi
  refine (change_le_comm R i M).trans ?_
  rw [norm_sub_rev,← ad_apply,← scalar_sub_left (R.Rg i) M z]
  exact (bracket_norm _ _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by norm_num)) (norm_nonneg _))

theorem delta_spin (h : GateAt A V u R.R) (hu : u ≠ 0)
    (v : Fin N → ℝ) (i : Fin n) :
    ‖vertexDelta R i (auxHom α _ (A.act v))‖ ≤ ‖linear A V u v i‖ := by
  have he := delta_equation h hu v i
  rw [smul_sub,vertexDelta_apply _ _ (linear _ _ _ _ _),sub_eq_iff_eq_add,
    show (2:ℂ) • linear A V u v i = linear A V u v i + linear A V u v i by rw [two_smul],
    show ∀ X Y : Joint α d n, X - Y + (Y + Y) = X + Y from fun X Y => by abel] at he
  have hx := congrArg norm he
  rw [norm_smul,Complex.norm_ofNat] at hx
  have hd : ‖(R.Rg i)ᴴ * linear A V u v i * R.Rg i‖ ≤ ‖linear A V u v i‖ := by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_unitary (R.Rg_unitary i).1,mul_one]
    exact (norm_mul_le _ _).trans_eq (by
      rw [l2_opNorm_conjTranspose,norm_unitary (R.Rg_unitary i).1,one_mul])
  exact le_of_mul_le_mul_left (hx.le.trans ((norm_add_le _ _).trans
    ((add_le_add hd le_rfl).trans_eq (two_mul _).symm))) (by norm_num : (0:ℝ) < 2)

omit [NeZero d] [Nonempty α] in
theorem delta_error (h : GateAt A V u R.R) (hu : u ≠ 0)
    (v : Fin N → ℝ) (i : Fin n) (hδ : 0 ≤ δ)
    (hd : ∀ M, ‖vertexDelta R i M‖ ≤ δ * ‖M‖) (hl : ‖linear A V u v i‖ ≤ δ*b) :
    ‖vertexDelta R i (auxHom α _ (A.act v)) - linear A V u v i‖ ≤ δ^2*b := by
  have h₁ := congrArg norm (delta_equation h hu v i)
  rw [norm_smul,Complex.norm_ofNat] at h₁
  refine (le_mul_of_one_le_left (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans ?_
  rw [h₁,sq,mul_assoc]
  exact (hd _).trans (mul_le_mul_of_nonneg_left hl hδ)

end Kpz.ThermalVertex
