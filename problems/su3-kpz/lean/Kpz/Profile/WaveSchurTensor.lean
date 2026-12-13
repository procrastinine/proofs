module

public import Kpz.Profile.WaveSchurCorrection

/-!
# A summable expansion into operators of rank one
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Schur.ComplexKernel

open UniformColour.Certificate.Square.Circle
open HalfLine Axis

attribute [local instance] nontrivial_space
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {b : ℝ → ℕ → ℝ} {L : ℝ} (h : ScalarFlow b) (hL : 0 ≤ L)


def integral : Kernels →L[ℂ] Op Space := Columns.inclusion ∘L Kernels.lift

lemma integral_eq (c : Kernels) : integral c = ideal.op (Kernels.lift c) := rfl

lemma tensor_action (f g : Functions) (v : Space) :
    integral (tensor f g) v = ⟪embed g,v⟫_ℂ • embed f := by
  rw [integral_eq,Kernels.action_op,comp_apply,← map_smul]
  apply congrArg embed
  ext x
  have hr : Kernels.rows (tensor f g) x = conj (f x) • embed g := by
    rw [← map_smul]
    apply congrArg embed
    ext y
    change conj (f x * conj (g y)) = conj (f x) • g y
    rw [map_mul,starRingEnd_self_apply,smul_eq_mul]
  change ⟪Kernels.rows (tensor f g) x,v⟫_ℂ = ⟪embed g,v⟫_ℂ • f x
  rw [hr,inner_smul_left,starRingEnd_self_apply,smul_eq_mul,mul_comm]

lemma on_circle (p : Point) : coordinate p ∈ annulus 1 := by
  exact ⟨(circle_one _).le,by rw [norm_inv,circle_one,inv_one]⟩

include h hL

lemma summable_pieces : Summable (piece b L) := by
  let A := |scale b L| * Real.exp (L*1^2) * 1
  let T := ((1:ℝ)+1) * Real.exp (2*L)
  refine .of_norm_bounded (((Real.summable_pow_div_factorial (2*L*T^2)).mul_right
    (2*A^2)).mul_left 2) ?_
  intro n
  refine (ContinuousMap.norm_le _ (by positivity)).mpr ?_
  intro p
  rw [piece_value,norm_mul,norm_mul,circle_one,mul_one,Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left (h.term_bound hL le_rfl _ (on_circle _) (on_circle _) n)
    (by norm_num)

theorem expansion : HasSum (piece b L) (Kernels.commuted (correction h hL)) := by
  have ht : ∑' n, piece b L n = Kernels.commuted (correction h hL) := by
    ext ⟨x,y⟩
    rw [← ContinuousMap.tsum_apply (summable_pieces h hL),
      Kernels.commuted_value (formula h hL)]
    simp_rw [piece_value]
    rw [tsum_mul_left]
    rfl
  exact ht ▸ (summable_pieces h hL).hasSum

theorem expansion_op (v : Space) :
    HasSum (fun n => integral (piece b L n) v)
      (bracket (signOp + integral (correction h hL)) (motion b 0) v) := by
  have hu := (expansion h hL).map integral integral.continuous
  rw [integral_eq,Kernels.op_commuted (shift_mode h) sign_mode] at hu
  exact hu.map (ContinuousLinearMap.apply ℂ Space v)
    (ContinuousLinearMap.apply ℂ Space v).continuous

end Kpz.Profile.Schur.ComplexKernel
