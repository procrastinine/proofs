module

public import Kpz.Profile.WaveSchurUnitary

/-!
# The prescribed shift and reversal along the moving basis
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology
open ContinuousLinearMap
open scoped lp InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Schur.HalfLine

open UniformColour.Certificate.Square.Circle


lemma nontrivial_space : Nontrivial Space :=
  ⟨⟨basis 0,0,basis.orthonormal.ne_zero 0⟩⟩

attribute [local instance] nontrivial_space

lemma half_norm (i : Fin 2) : ‖split.axis i‖ ≤ 1 :=
  LinearIsometry.norm_toContinuousLinearMap_le _

lemma block_bound (A : Blocks (Op Seq)) (h : ∀ i j, ‖A i j‖ ≤ 2) :
    ‖split.block A‖ ≤ 8 := by
  change ‖∑ i, ∑ j, split.axis i ∘L A i j ∘L adjoint (split.axis j)‖ ≤ _
  have hb (i j : Fin 2) : ‖split.axis i ∘L A i j ∘L adjoint (split.axis j)‖ ≤ 2 := by
    have hj : ‖adjoint (split.axis j)‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]; exact half_norm j
    refine (opNorm_comp_le _ _).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) (half_norm i)).trans ?_
    exact (opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hj).trans (h i j))
  simp only [Fin.sum_univ_two]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_
  linarith only [hb 0 0,hb 0 1,hb 1 0,hb 1 1]

private lemma entries {U B C : Op Seq} (hu : ‖U‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hc : ‖C‖ ≤ 1)
    (i j : Fin 2) : ‖rotation U B C i j‖ ≤ 2 := by
  have hh {A D : Op Seq} (ha : ‖A‖ ≤ 1) (hd : ‖D‖ ≤ 1) : ‖A*D‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hd).trans ha)
  have hs : ‖star U‖ ≤ 1 := by rw [norm_star]; exact hu
  have ht : ‖(1/2:ℝ) • (star U*star U-U*U)‖ ≤ 2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith only [norm_sub_le (star U*star U) (U*U),hh hu hu,hh hs hs]
  have hm : ‖mixed U B C‖ ≤ 2 := by
    rw [mixed,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith only [norm_add_le (B*U-U*C-star U*B) (C*star U),
      norm_sub_le (B*U-U*C) (star U*B),norm_sub_le (B*U) (U*C),
      hh hb hu,hh hu hc,hh hs hb,hh hc hs]
  fin_cases i <;> fin_cases j
  · exact ht
  · exact hm
  · exact hm
  · exact ht

def W (b : ℝ → ℕ → ℝ) := Propagator.move (turn b)
def J : Op Space := split.block (flip (Op Seq))
def signOp : Op Space := split.block (sign (Op Seq))
def involution (b : ℝ → ℕ → ℝ) (x : ℝ) := W b x * signOp * star (W b x)

lemma start (b : ℝ → ℕ → ℝ) : W b 0 = 1 := Propagator.initial _

variable {b : ℝ → ℕ → ℝ} (h : ScalarFlow b) {x : ℝ}

include h

theorem bound (hx : 0 ≤ x) : ‖turn b x‖ ≤ 8 := by
  apply block_bound
  apply entries
  · exact (norm_mul_le forward (rOp b x)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) forward_norm).trans
        ((r_diag h hx).bound zero_le_one (rad_le h hx)))
  · exact (b_diag h hx).bound zero_le_one (fun i => h.bounded x hx (i+1))
  · exact (c_diag h hx).bound zero_le_one (h.bounded x hx)

theorem unitary_W (hx : 0 ≤ x) : W b x ∈ unitary (Op Space) :=
  Propagator.unitary (turn_cont h) (M:=8) (by norm_num)
    (fun _ ht => bound h ht) (fun _ ht => turn_skew h ht) hx

theorem W_deriv (hx : 0 ≤ x) : HasDerivAt (W b) (W b x * turn b x) x :=
  Propagator.derivative (turn_cont h) (M:=8) (by norm_num) (fun _ ht => bound h ht) hx

theorem move_shift (hx : 0 ≤ x) : star (W b x) * motion b 0 * W b x = motion b x :=
  Propagator.conjugate (turn_cont h) (M:=8) (by norm_num) (fun _ ht => bound h ht)
    (fun _ ht => turn_skew h ht) (A:=motion b) (fun _ ht => motion_deriv h ht) hx

omit h in
lemma commute_J (b : ℝ → ℕ → ℝ) (x : ℝ) : J * turn b x = turn b x * J := by
  rw [J,turn,← map_mul,← map_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation,flip]

theorem move_flip (hx : 0 ≤ x) : star (W b x) * J * W b x = J := by
  refine Propagator.conjugate (turn_cont h) (M:=8) (by norm_num) (fun _ ht => bound h ht)
    (fun _ ht => turn_skew h ht) (A:=fun _ => J) ?_ hx
  intro t _
  rw [bracket,commute_J,sub_self]
  exact hasDerivWithinAt_const _ _ _

theorem moves (hx : 0 ≤ x) :
    StrongDeriv (involution b) (flow (motion b 0) (involution b x)) x :=
  transported_deriv split.block (fun _ ht => unitary_W h ht) hx (move_shift h hx)
    (b_diag h hx).self (c_diag h hx).self (strong (W_deriv h hx).hasDerivWithinAt)

end Kpz.Profile.Schur.HalfLine
