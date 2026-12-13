module

public import Quench.Kubo.MovingMark
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Dynamical commutator comparison in the operator norm
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo.Locality

open Matrix NormedSpace
open scoped Classical Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  {X Y D M : Matrix I I ℂ} {A B : ℝ}

local notation "Op" => Matrix I I ℂ


def turn (X : Op) (t : ℝ) := exp (t • Complex.I • X)
def evolve (X D : Op) (t : ℝ) := turn X t * D * turn X (-t)

omit [Nonempty I] in
theorem turn_zero (X : Op) : turn X 0 = 1 := by simp [turn]

omit [Nonempty I] in
theorem evolve_zero (X D : Op) : evolve X D 0 = D := by simp [evolve,turn_zero]

omit [Nonempty I] in
theorem inverse (X : Op) (t : ℝ) : turn X (-t) * turn X t = 1 := by
  rw [turn,turn,neg_smul, ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • Complex.I • X)).neg_left,
    neg_add_cancel,exp_zero]

omit [Nonempty I] in
theorem turn_star (hX : X.IsHermitian) (t : ℝ) : (turn X t)ᴴ = turn X (-t) := by
  rw [turn,turn,← Matrix.exp_conjTranspose,conjTranspose_smul,conjTranspose_smul,hX.eq]
  simp

theorem turn_norm (hX : X.IsHermitian) (t : ℝ) : ‖turn X t‖ = 1 := by
  have h := l2_opNorm_conjTranspose_mul_self (turn X t)
  rw [turn_star hX,inverse,norm_one] at h
  nlinarith [norm_nonneg (turn X t)]

theorem evolve_norm (hX : X.IsHermitian) (D : Op) (t : ℝ) : ‖evolve X D t‖ = ‖D‖ := by
  have h (D : Op) (t : ℝ) : ‖evolve X D t‖ ≤ ‖D‖ := by
    unfold evolve
    refine (norm_mul_le _ _).trans ?_
    rw [turn_norm hX,mul_one]
    simpa only [turn_norm hX,one_mul] using norm_mul_le (turn X t) D
  refine le_antisymm (h D t) ?_
  have he := h (evolve X D t) (-t)
  unfold evolve at he
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,inverse,one_mul,Matrix.mul_assoc,
    neg_neg,inverse,mul_one] at he
  exact he

omit [Nonempty I] in
theorem deriv_evolve (X D : Op) (t : ℝ) :
    HasDerivAt (evolve X D) (⁅Complex.I • X, evolve X D t⁆) t := by
  have h₁ := hasDerivAt_exp_smul_const' (Complex.I • X) t
  have h₂ := (hasDerivAt_exp_smul_const (Complex.I • X) (-t)).scomp t (hasDerivAt_neg t)
  refine ((h₁.mul_const D).fun_mul h₂).congr_deriv ?_
  simp only [Function.comp_apply,neg_smul,one_smul,evolve,turn,Ring.lie_def,
    Matrix.mul_assoc,mul_neg,sub_eq_add_neg]

omit [Nonempty I] in
theorem deriv_frame (X : Op) {u : ℝ → Op} {u' : Op} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s => evolve X (u s) (-s))
      (evolve X (u' - ⁅Complex.I • X, u t⁆) (-t)) t := by
  have h₁ := (hasDerivAt_exp_smul_const (Complex.I • X) (-t)).scomp t (hasDerivAt_neg t)
  have h₂ := hasDerivAt_exp_smul_const' (Complex.I • X) t
  simp only [evolve,neg_neg,turn]
  refine ((h₁.fun_mul hu).fun_mul h₂).congr_deriv ?_
  simp only [Function.comp_apply,neg_smul,one_smul,Ring.lie_def]
  noncomm_ring

omit [Fintype I] [DecidableEq I] [Nonempty I] in
private theorem fence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hf : ∀ x, HasDerivAt f (g x) x) (h₀ : ‖f 0‖ ≤ A)
    (hb : ∀ x, ‖g x‖ ≤ B * (A * Real.exp (B*|x|))) (t : ℝ) :
    ‖f t‖ ≤ A * Real.exp (B*|t|) := by
  have h {f g : ℝ → E} (hf : ∀ x, HasDerivAt f (g x) x) (h₀ : ‖f 0‖ ≤ A)
      (hb : ∀ x, ‖g x‖ ≤ B * (A * Real.exp (B*|x|))) (t : ℝ) (ht : 0 ≤ t) :
      ‖f t‖ ≤ A * Real.exp (B*t) := by
    have hd (x : ℝ) : HasDerivAt (fun y => A * Real.exp (B*y)) (B * (A * Real.exp (B*x))) x :=
      ((((hasDerivAt_id' x).const_mul B).exp).const_mul A).congr_deriv (by ring)
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := f) (a := 0) (b := t)
      (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x _ => (hf x).hasDerivWithinAt) (by simpa using h₀) hd ?_ (Set.right_mem_Icc.mpr ht)
    exact fun x hx => by simpa only [abs_of_nonneg hx.1] using hb x
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact h hf h₀ hb t ht
  have he (x : ℝ) : HasDerivAt (fun s => f (-s)) (-g (-x)) x := by
    simpa only [Function.comp_def,neg_smul,one_smul] using (hf (-x)).scomp x (hasDerivAt_neg x)
  rw [abs_of_nonpos ht]
  simpa only [neg_neg] using h he (by simpa using h₀)
    (fun x => by simpa using hb (-x)) (-t) (neg_nonneg.mpr ht)

theorem frame_bound (hX : X.IsHermitian) {u v : ℝ → Op}
    (hu : ∀ t, HasDerivAt u (v t) t) (h₀ : ‖u 0‖ ≤ A)
    (hb : ∀ t, ‖v t - ⁅Complex.I • X,u t⁆‖ ≤ B * (A * Real.exp (B*|t|))) (t : ℝ) :
    ‖u t‖ ≤ A * Real.exp (B*|t|) := by
  have h := fence (fun s => deriv_frame X (hu s))
    (by simpa only [evolve_norm hX] using h₀ : ‖evolve X (u 0) (-0)‖ ≤ A)
    (B := B) (fun s => by simpa only [evolve_norm hX] using hb s) t
  rwa [evolve_norm hX] at h

theorem compare_bound (hY : Y.IsHermitian) (h₀ : 0 ≤ A)
    (hb : ∀ t, ‖⁅X-Y,evolve X D t⁆‖ ≤ B * (A * Real.exp (B*|t|))) (t : ℝ) :
    ‖evolve X D t - evolve Y D t‖ ≤ A * Real.exp (B*|t|) := by
  refine frame_bound hY (fun s => (deriv_evolve X D s).fun_sub (deriv_evolve Y D s))
    (by simpa only [evolve_zero,sub_self,norm_zero]) (B := B) ?_ t
  intro s
  rw [lie_sub,sub_sub_sub_cancel_right,← sub_lie,← smul_sub,smul_lie,norm_smul,
    Complex.norm_I,one_mul]
  exact hb s

theorem commutator_bound (hX : X.IsHermitian) (h₀ : ‖⁅M,D⁆‖ ≤ A)
    (hb : ∀ t, ‖⁅⁅M,X⁆,evolve X D t⁆‖ ≤ B * (A * Real.exp (B*|t|))) (t : ℝ) :
    ‖⁅M,evolve X D t⁆‖ ≤ A * Real.exp (B*|t|) := by
  have hd (s : ℝ) : HasDerivAt (fun u => ⁅M,evolve X D u⁆)
      (⁅M,⁅Complex.I • X,evolve X D s⁆⁆) s := by
    rw [Ring.lie_def]
    exact ((deriv_evolve X D s).const_mul M).fun_sub ((deriv_evolve X D s).mul_const M)
  refine frame_bound hX hd (by rwa [evolve_zero]) (B := B) ?_ t
  intro s
  rw [leibniz_lie M,add_sub_cancel_right,lie_smul,smul_lie,norm_smul,Complex.norm_I,one_mul]
  exact hb s

omit [Nonempty I] in
theorem lie_norm (X Y : Op) : ‖⁅X,Y⁆‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  rw [Ring.lie_def]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq (by ring))

omit [Nonempty I] in
theorem double_norm (hX : ‖X‖ ≤ B) (hY : ‖Y‖ ≤ B)
    (hx : ‖⁅X,D⁆‖ ≤ A) (hy : ‖⁅Y,D⁆‖ ≤ A) : ‖⁅⁅X,Y⁆,D⁆‖ ≤ 4*B*A := by
  rw [eq_sub_of_add_eq (leibniz_lie X Y D).symm]
  refine (norm_sub_le _ _).trans ((add_le_add (lie_norm _ _) (lie_norm _ _)).trans ?_)
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left hX zero_le_two) hy
    (norm_nonneg _) (mul_nonneg zero_le_two ((norm_nonneg _).trans hX))
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left hY zero_le_two) hx
    (norm_nonneg _) (mul_nonneg zero_le_two ((norm_nonneg _).trans hY))
  linarith

end Quench.Potts.Kubo.Locality
end
