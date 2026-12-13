module

public import Kpz.Profile.WaveSchurTurn
public import Kpz.Profile.WaveSchurExistence

/-!
# A canonical solution of the square evolution on the Fourier circle
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology
open ContinuousLinearMap
open scoped lp InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Schur.HalfLine

open UniformColour.Certificate.Square.Circle

attribute [local instance] nontrivial_space


lemma mode_pos (n : ℕ) : split.axis 0 (std n) = basis (n:ℤ) := by
  change half 0 _ = _
  rw [half_std]
  rfl

lemma mode_neg (n : ℕ) : split.axis 1 (std n) = basis (-(n:ℤ)-1) := by
  change half 1 _ = _
  rw [half_std]
  rfl

lemma basis_cases (i : ℤ) : (∃ n : ℕ, i = n) ∨ ∃ n : ℕ, i = -(n:ℤ)-1 := by
  by_cases hi : 0 ≤ i
  · exact .inl ⟨i.toNat,by omega⟩
  · exact .inr ⟨(-i-1).toNat,by omega⟩

lemma reversal_mode (i : ℤ) : J (basis i) = basis (-i-1) := by
  rcases basis_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · rw [J,← mode_pos,split.block_axis]
    simp [flip,mode_neg]
  rw [J,← mode_neg,split.block_axis]
  simp [flip,mode_pos]

lemma sign_mode (i : ℤ) :
    signOp (basis i) = if 0 ≤ i then basis i else -(basis i) := by
  rcases basis_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · rw [signOp,← mode_pos,split.block_axis]
    simp [sign]
  rw [signOp,← mode_neg,split.block_axis]
  rw [ite_eq_right (by omega)]
  simp [sign]

variable {b : ℝ → ℕ → ℝ} (h : ScalarFlow b) {x : ℝ}

include h

lemma shift_pos (hx : 0 ≤ x) (i : ℕ) :
    motion b x (basis i) =
      radius (b x) i • basis ((i:ℤ)+1) - b x (i+1) • basis (-(i:ℤ)-1) := by
  rw [motion,← mode_pos,split.block_axis]
  simp [shift,u_std h hx,b_diag h hx _,ContinuousLinearMap.map_smul_of_tower,mode_neg,mode_pos,
    sub_eq_add_neg]

lemma shift_neg (hx : 0 ≤ x) (i : ℕ) :
    motion b x (basis (-((i+1:ℕ):ℤ)-1)) =
      b x (i+1) • basis ((i:ℤ)+1) + radius (b x) i • basis (-(i:ℤ)-1) := by
  rw [motion,← mode_neg,split.block_axis]
  simp [shift,u_back h hx,c_diag h hx _,ContinuousLinearMap.map_smul_of_tower,mode_neg,mode_pos]

lemma shift_zero (hx : 0 ≤ x) : motion b x (basis (-1)) = basis 0 := by
  rw [show (-1:ℤ) = -(↑(0:ℕ):ℤ)-1 by simp,motion,← mode_neg,split.block_axis]
  simp [shift,u_zero,c_diag h hx _,h.boundary _ hx,mode_pos]

theorem shift_mode (i : ℤ) : motion b 0 (basis i) = basis (i+1) := by
  rcases basis_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · rw [shift_pos h le_rfl]
    simp [radius,h.initial]
  cases n with
  | zero => simpa using shift_zero h le_rfl
  | succ n =>
    rw [shift_neg h le_rfl]
    simp [radius,h.initial]
    congr 1
    omega

theorem back_mode (i : ℤ) : star (motion b 0) (basis i) = basis (i-1) := by
  apply test basis
  intro j
  rw [star_eq_adjoint,adjoint_inner_right,shift_mode h]
  simp only [orthonormal_iff_ite.mp basis.orthonormal,show j+1=i ↔ j=i-1 by omega]

lemma unitary_shift : motion b 0 ∈ unitary (Op Space) := by
  rw [Unitary.mem_iff]
  constructor
  · apply ext basis
    intro i
    rw [mul_apply_eq_comp,shift_mode h,back_mode h,add_sub_cancel_right,one_apply_eq_self]
  · apply ext basis
    intro i
    rw [mul_apply_eq_comp,back_mode h,shift_mode h,sub_add_cancel,one_apply_eq_self]

lemma unitary_sign (hx : 0 ≤ x) : involution b x ∈ unitary (Op Space) :=
  mul_mem (mul_mem (unitary_W h hx) (sign_unitary split.block))
    (Unitary.star_mem (unitary_W h hx))

def realization : UniformColour.Certificate.Square.Basis Seq Space where
  split := split
  a := data h
  W := W b
  K := involution b
  Z := motion b 0
  J := J
  dense := std.dense_span.ge
  first := h.boundary
  zero := h.initial
  unitaryZ := unitary_shift h
  unitaryW := fun _ ht => unitary_W h ht
  shift := fun _ ht => move_shift h ht
  flip := fun _ ht => move_flip h ht
  rotation := fun _ ht => strong (W_deriv h ht).hasDerivWithinAt
  bounded := fun _ ht => (CStarRing.norm_of_mem_unitary (unitary_sign h ht)).le
  evolution := fun _ ht => moves h ht
  initial := rfl

omit h in
lemma initial_mode (b : ℝ → ℕ → ℝ) (i : ℤ) :
    involution b 0 (basis i) = if 0 ≤ i then basis i else -(basis i) := by
  rw [involution,start,star_one,one_mul,mul_one,sign_mode]

/-- A moving basis and a solution, with no hypotheses on the flow. -/
def canonical := realization Picard.flow

end Kpz.Profile.Schur.HalfLine
