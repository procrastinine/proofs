import Kpz.Profile.ScatterGaugeFourth

/-!
# A commutator inserted in a multilinear form

For skew-Hermitian spins the infinitesimal change of frame is the
ordinary commutator. Inserting it in a multilinear test introduces
one extra argument, with a norm cost at most two.
-/

noncomputable section
open Finset Function

namespace Kpz.Profile.Gauge

variable {E α : Type} [NormedRing E] [NormedAlgebra ℝ E]

def turn (x y : E) := x*y-y*x

omit [NormedAlgebra ℝ E] in
lemma turn_bound (x y : E) : ‖turn x y‖ ≤ 2*‖x‖*‖y‖ := by
  apply (norm_sub_le _ _).trans
  exact (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq (by ring)

omit [NormedAlgebra ℝ E] in
lemma turn_add (x y z : E) : turn (x+y) z = turn x z + turn y z := by
  rw [turn,turn,turn,add_mul,mul_add]
  abel

omit [NormedAlgebra ℝ E] in
lemma turn_add_right (x y z : E) : turn x (y+z) = turn x y + turn x z := by
  rw [turn,turn,turn,add_mul,mul_add]
  abel

lemma turn_smul (c : ℝ) (x y : E) : turn (c • x) y = c • turn x y := by
  rw [turn,turn,smul_mul_assoc,mul_smul_comm,smul_sub]

lemma turn_smul_right (c : ℝ) (x y : E) : turn x (c • y) = c • turn x y := by
  rw [turn,turn,smul_mul_assoc,mul_smul_comm,smul_sub]

omit [NormedAlgebra ℝ E] in
lemma turn_jacobi (x y z : E) :
    turn (turn x y) z = turn (turn x z) y + turn x (turn y z) := by
  unfold turn
  noncomm_ring

variable [DecidableEq α]

def shifted (a : α) (x : Option α → E) :=
  update (fun i => x (some i)) a (turn (x (some a)) (x none))

omit [NormedAlgebra ℝ E] in
lemma shifted_none [DecidableEq (Option α)] (a : α) (x : Option α → E) (y : E) :
    shifted a (update x none y) =
      update (shifted a x) a (turn (x (some a)) y) := by
  funext i
  by_cases hi : i = a <;> simp [hi,shifted]

omit [NormedAlgebra ℝ E] in
lemma shifted_some [DecidableEq (Option α)] (a b : α) (x : Option α → E) (y : E) :
    shifted a (update x (some b) y) =
      update (shifted a x) b (if b = a then turn y (x none) else y) := by
  funext i
  by_cases hb : b = a
  · subst b
    by_cases hi : i = a <;> simp [hi,shifted]
  by_cases hi : i = b
  · subst i
    simp [hb,shifted]
  by_cases hj : i = a
  · subst i
    simp [hi,hb,shifted]
  simp [hi,hj,hb,shifted]

def insertTurn (a : α) (W : Form α E E) : Form (Option α) E E where
  toFun x := W (shifted a x)
  map_update_add' := by
    intro _ x i y z
    cases i with
    | none => simp only [shifted_none,turn_add_right,W.map_update_add]
    | some b =>
      by_cases h : b = a <;> simp only [shifted_some,h,ite_true,ite_false,
        turn_add,W.map_update_add]
  map_update_smul' := by
    intro _ x i c y
    cases i with
    | none => simp only [shifted_none,turn_smul_right,W.map_update_smul,RingHom.id_apply]
    | some b =>
      by_cases h : b = a <;> simp only [shifted_some,h,ite_true,ite_false,
        turn_smul,W.map_update_smul,RingHom.id_apply]
  cont := by
    refine W.cont.comp (continuous_pi fun i => ?_)
    by_cases hi : i = a
    · subst i
      simp only [shifted,update_self,turn]
      fun_prop
    · simp only [shifted,update_of_ne hi]
      exact continuous_apply _

lemma insertTurn_apply (a : α) (W : Form α E E) (x : Option α → E) :
    insertTurn a W x = W (shifted a x) := rfl

variable [Fintype α]

theorem insertTurn_norm (a : α) (W : Form α E E) : ‖insertTurn a W‖ ≤ 2*‖W‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) (fun x => ?_)
  apply (W.le_opNorm (shifted a x)).trans
  have h : ∏ i, ‖shifted a x i‖ ≤ 2*(∏ i, ‖x i‖) := by
    rw [Fintype.prod_option,←mul_prod_erase _ _ (mem_univ a),
      ← mul_prod_erase _ (fun i => ‖x (some i)‖) (mem_univ a)]
    have he : ∏ i ∈ univ.erase a, ‖shifted a x i‖ = ∏ i ∈ univ.erase a, ‖x (some i)‖ := by
      exact prod_congr rfl (fun i hi => by rw [shifted,update_of_ne (mem_erase.mp hi).1])
    rw [he,shifted,update_self]
    exact (mul_le_mul_of_nonneg_right (turn_bound _ _) (by positivity)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)

end Kpz.Profile.Gauge
