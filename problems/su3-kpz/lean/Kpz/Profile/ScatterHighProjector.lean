import Kpz.Profile.ScatterFlag

/-!
# The projector on the highest line

The preserving-block equations distinguish the highest line at the
coordinate plane. The first moment on this line is the plane itself
multiplied by the width.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset

namespace Kpz.Profile.Scatter.RectangleModule

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d a s : ℕ}
  (R : RectangleModule ι d a s)

/-- A normalized pure state satisfying the transported highest equations. -/
structure Marks (P : Plane (Fin d)) (F : Plane ι) : Prop where
  normalized : trace F.val = 1
  weight : ∀ M, R.action (preserving P M) * F.val = ((s : ℂ) * trace (P.val * M)) • F.val

/-- The normalized line in the rectangular module over the coordinate plane. -/
def highProjector : Plane ι :=
  ⟨vecMulVec R.ξ (star R.ξ), by
    constructor
    · change _ * _ = _
      rw [vecMulVec_mul_vecMulVec, R.unit, one_smul]
    change _ᴴ = _
    rw [conjTranspose_vecMulVec, star_star]⟩

lemma trace_highProjector : trace R.highProjector.val = 1 := by
  rw [highProjector, trace_vecMulVec, dotProduct_comm, R.unit]

lemma test_single (M : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) (c : ℂ) :
    (s : ℂ) * trace (M * Matrix.single j i c) = c * ((s : ℂ) * M i j) := by
  rw [trace_mul_comm, trace_single_mul, smul_eq_mul]
  ring

lemma high_value (M : Matrix (Fin d) (Fin d) ℂ) :
    R.action (preserving (firstBlock d a) M) *ᵥ R.ξ =
      ((s : ℂ) * trace ((firstBlock d a).val * M)) • R.ξ := by
  induction M using Matrix.induction_on' with
  | h_zero => simp [preserving]
  | h_add M N hm hn =>
    have eq (P : Plane (Fin d)) :
        preserving P (M + N) = preserving P M + preserving P N := by
      rw [preserving, Matrix.mul_add, Matrix.add_mul, add_sub_add_comm]
      rfl
    rw [eq, map_add, add_mulVec, hm, hn, Matrix.mul_add, trace_add, mul_add, add_smul]
  | h_std_basis j i c =>
    rw [preserving_single, test_single, firstBlock_moment]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left (show i.val < a ∨ a ≤ i.val from lt_or_ge _ _), ite_eq_left rfl,
        R.action_single, smul_mulVec, R.toPrimitive.highest.diag, smul_smul]
    rw [ite_eq_right h, mul_zero, zero_smul]
    split_ifs with g
    · rw [R.action_single, smul_mulVec]
      rcases g with g | g
      · rw [R.hw.inside j g, ite_eq_right h, smul_zero]
      rw [R.hw.outside i g, smul_zero]
    rw [map_zero, zero_mulVec]

lemma marks_high : R.Marks (firstBlock d a) R.highProjector where
  normalized := R.trace_highProjector
  weight M := by rw [highProjector, mul_vecMulVec, R.high_value, smul_vecMulVec]

lemma moment_high (M : Matrix (Fin d) (Fin d) ℂ) :
    trace (R.highProjector.val * R.action M) = (s : ℂ) * trace ((firstBlock d a).val * M) := by
  induction M using Matrix.induction_on' with
  | h_zero => simp
  | h_add M N hm hn =>
    rw [map_add, Matrix.mul_add, trace_add, hm, hn, Matrix.mul_add, trace_add, mul_add]
  | h_std_basis j i c =>
    rw [R.action_single, Matrix.mul_smul, trace_smul, highProjector, vecMulVec_mul, trace_vecMulVec,
      dotProduct_comm, ← dotProduct_mulVec, R.toPrimitive.highest_moment, test_single,
      firstBlock_moment, smul_eq_mul]

end Kpz.Profile.Scatter.RectangleModule
