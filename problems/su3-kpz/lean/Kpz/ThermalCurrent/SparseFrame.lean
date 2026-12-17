import Kpz.ThermalCurrent.VertexDerivative

/-!
# Comparing transport to an approximate commutator equation

Let U be the product of the gates at a common angle. In the frame
obtained by conjugation by U, the error in the equation controls the
change in the observable. Pairwise commutators occur only in the
derivative of the exact product, with a quadratic cost in the number
of selected sites.
-/

noncomputable section
open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalTransport
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator
namespace Kpz.ThermalCurrent.Turn

variable {τ : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ]
  {n : ℕ} {Z : Fin n → Matrix τ τ ℂ} {ε : ℝ}

omit [Nonempty τ] in
theorem product_diff (hz : ∀ i, Valid (Z i)) (S : Finset (Fin n)) (t : ℝ) :
    DifferentiableAt ℝ (product Z S) t := by
  induction S using Finset.induction_on_min with
  | empty =>
    rw [show product Z ∅ = fun _ => 1 from funext fun _ => by simp [product]]
    exact differentiableAt_const _
  | insert i S hi ih =>
    rw [show product Z (insert i S) = fun u => product Z S u * gate (Z i) u from
      funext fun u => product_next u hi]
    exact ih.mul ((hz i).derivative t).differentiableAt

omit [Nonempty τ] in
theorem undo {U : Matrix τ τ ℂ} (hu : Uᴴ * U = 1) (D : Matrix τ τ ℂ) :
    U * (Uᴴ * D * U) * Uᴴ = D := by
  simp only [Matrix.mul_assoc, mul_eq_one_comm.mp hu,Matrix.mul_one]
  rw [← Matrix.mul_assoc,mul_eq_one_comm.mp hu,Matrix.one_mul]

theorem frame_bound (hz : ∀ i, Valid (Z i)) (hε : 0 ≤ ε)
    (hc : ∀ i j, i ≠ j → ‖adM (Z j) (Z i)‖ ≤ ε)
    (S : Finset (Fin n)) {M K : ℝ} {X : ℝ → Matrix τ τ ℂ}
    (hb : ∀ t, ‖X t‖ ≤ M)
    (h : ∀ t, ∃ D, HasDerivAt X D t ∧ ‖D - adM (X t) (∑ i ∈ S, Z i)‖ ≤ K) :
    ‖path Z S (Real.pi/2) (X 0) - X (Real.pi/2)‖ ≤
      ((S.card:ℝ)^2 * M * ε + K) * (Real.pi/2) := by
  let U := product Z S
  let Y (t : ℝ) := U t * X t * (U t)ᴴ
  have hu (t : ℝ) : (U t)ᴴ * U t = 1 := product_unitary t hz S
  have hu' (t : ℝ) : ((U t)ᴴ)ᴴ * (U t)ᴴ = 1 := by
    rw [conjTranspose_conjTranspose,mul_eq_one_comm.mp (hu t)]
  have he (t : ℝ) : (U t)ᴴ * Y t * U t = X t := by
    simpa only [conjTranspose_conjTranspose,Y] using undo (hu' t) (X t)
  have hd (t : ℝ) : ∃ F, HasDerivAt Y F t ∧ ‖F‖ ≤ (S.card:ℝ)^2 * M * ε + K := by
    obtain ⟨D,hD,hd⟩ := h t
    have hU : DifferentiableAt ℝ U t := product_diff hz S t
    have hY : DifferentiableAt ℝ Y t :=
      (hU.mul hD.differentiableAt).mul hU.star
    refine ⟨_,hY.hasDerivAt,?_⟩
    obtain ⟨A,hA,ha⟩ := path_derivative t hz hε hc S (Y t)
    have hh : D = A + (U t)ᴴ * deriv Y t * U t := by
      have h' := ((hU.hasDerivAt.star.mul ((hY.hasDerivAt).sub_const (Y t))).mul
        hU.hasDerivAt)
      refine hD.unique ((hA.add h').congr_of_eventuallyEq ?_ |>.congr_deriv ?_)
      · refine Filter.Eventually.of_forall fun x => ?_
        change X x = (U x)ᴴ * Y t * U x + (U x)ᴴ * (Y x - Y t) * U x
        rw [Matrix.mul_sub,Matrix.sub_mul,add_sub_cancel,he]
      · simp
        rfl
    rw [show path Z S t (Y t) = X t from he t] at ha
    have hy : ‖Y t‖ ≤ M := by
      simpa only [Y,conjTranspose_conjTranspose] using
        (sandwich_norm (hu' t) (X t)).trans (hb t)
    have hb' := sandwich_norm (hu' t) ((U t)ᴴ * deriv Y t * U t)
    rw [conjTranspose_conjTranspose,undo (hu t),eq_sub_of_add_eq' hh.symm] at hb'
    refine hb'.trans ((norm_sub_le_norm_sub_add_norm_sub _ (adM (X t) (∑ i ∈ S, Z i)) _).trans ?_)
    rw [norm_sub_rev _ A,add_comm]
    exact add_le_add (ha.trans (by gcongr)) hd
  choose F hF hf using hd
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Y) (s := Set.univ) (fun t _ => (hF t).hasDerivWithinAt) (fun t _ => hf t)
    convex_univ (Set.mem_univ 0) (Set.mem_univ (Real.pi/2))
  rw [sub_zero,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < Real.pi/2),norm_sub_rev] at hmvt
  have ht := (sandwich_norm (hu (Real.pi/2)) _).trans hmvt
  rw [Matrix.mul_sub,Matrix.sub_mul,he,
    show Y 0 = X 0 by simp [Y,U,product_zero]] at ht
  exact ht

end Kpz.ThermalCurrent.Turn
