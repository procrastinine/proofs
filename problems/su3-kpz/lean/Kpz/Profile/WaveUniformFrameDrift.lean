module

public import Kpz.Profile.WaveUniformSubmultiplicative

/-!
# Bounding the signed drift

The drift is diagonal in block coordinates. Bounds for the operator
norms in both directions control its contribution to the mean
square of the logarithms independently of the number of blocks.
-/

@[expose] public section

noncomputable section

open Real Set Matrix
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {n k : ℕ} {A : SquareMatrix n} {a : ℝ}

structure Drift (A : SquareMatrix n) (a : ℝ) : Prop where
  forward : ‖A‖ ≤ exp |a|
  backward : ∃ Y : SquareMatrix n, Y*A = 1 ∧ ‖Y‖ ≤ exp |a|

lemma Drift.diagonal (a : ℝ) (c : Fin n → ℝ) (hc : ∀ i, |c i| ≤ 1) :
    Drift (Matrix.diagonal fun i => (exp (c i * a):ℂ)) a := by
  have hp (x : ℝ) (hx : |x| ≤ 1) : ‖(exp (x*a):ℂ)‖ ≤ exp |a| := by
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hx
  constructor
  · rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun i => hp _ (hc i)
  refine ⟨Matrix.diagonal fun i => (exp (-c i * a):ℂ),?_,?_⟩
  · rw [diagonal_mul_diagonal,← Matrix.diagonal_one]
    congr 1
    funext i
    rw [← Complex.ofReal_mul,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,
      Complex.ofReal_one]
  rw [Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun i => hp _ (by rw [abs_neg]; exact hc i)

lemma Drift.invertible (h : Drift A a) : A.det ≠ 0 := by
  obtain ⟨Y,hY,_⟩ := h.backward
  intro he
  have hh := congrArg Matrix.det hY
  simp [det_mul,he] at hh

private lemma conjugate_bound {B U V : SquareMatrix n} (hU : Uᴴ * U = 1)
    (hV : Vᴴ * V = 1) : ‖U * B * V‖ ≤ ‖B‖ := by
  calc
    _ ≤ ‖U * B‖ * ‖V‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖U * B‖ := mul_le_of_le_one_right (norm_nonneg _) (isometry_norm hV)
    _ ≤ ‖U‖ * ‖B‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖B‖ := mul_le_of_le_one_left (norm_nonneg _) (isometry_norm hU)

private lemma diag_le {g : ℕ → ℝ} (hs : ‖stretches n g‖ ≤ exp a)
    (i : ℕ) (hi : i < n) : g i ≤ a := by
  rw [stretches, Matrix.l2_opNorm_diagonal] at hs
  have hu := (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mp hs ⟨i,hi⟩
  simpa only [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.exp_le_exp] using hu

lemma Drift.logarithms_le (h : Drift A a) (i : ℕ) (hi : i < n) :
    |logarithms A i| ≤ |a| := by
  obtain ⟨U,V,hU,hV,he⟩ := (canonical h.invertible).factors
  have hu : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hv : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  have h₁ : stretches n (logarithms A) = Uᴴ * A * Vᴴ := by
    conv_rhs => rw [he]
    simp only [← Matrix.mul_assoc,hU,Matrix.one_mul]
    rw [Matrix.mul_assoc,hv,Matrix.mul_one]
  have hu' : Uᴴᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose,hu]
  have hv' : Vᴴᴴ * Vᴴ = 1 := by rw [conjTranspose_conjTranspose,hv]
  obtain ⟨Y,hY,hy⟩ := h.backward
  have h₂ : stretches n (fun j => -logarithms A j) = V * Y * U := by
    have hx := reciprocal_stretches n (logarithms A)
    have hz : V * Y * U * stretches n (logarithms A) = 1 := by
      rw [h₁,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ U Uᴴ,hu,Matrix.mul_one,
        Matrix.mul_assoc _ Y A,hY,Matrix.mul_one,hv]
    exact left_inv_eq_right_inv hz hx |>.symm
  rw [abs_le]
  exact ⟨neg_le.mp (diag_le (h₂ ▸ (conjugate_bound hV hU).trans hy) i hi),
    diag_le (h₁ ▸ (conjugate_bound hu' hv').trans h.forward) i hi⟩

lemma Drift.bound (h : Drift A a) : √(stretchSq A) ≤ |a| * √n := by
  have hu : stretchSq A ≤ ∑ _i ∈ Finset.range n, |a|^2 := by
    apply Finset.sum_le_sum
    intro i hi
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.logarithms_le _ (Finset.mem_range.mp hi)) _
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm] at hu
  simpa only [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (abs_nonneg _)] using Real.sqrt_le_sqrt hu

lemma stretch_list (X : Fin k → SquareMatrix n) (hx : ∀ i, (X i).det ≠ 0) :
    (List.ofFn X).prod.det ≠ 0 ∧
      √(stretchSq (List.ofFn X).prod) ≤ ∑ i, √(stretchSq (X i)) := by
  induction k with
  | zero =>
    have h₀ : stretchSq (1 : SquareMatrix n) = 0 := by
      have hh : Singular (1 : SquareMatrix n) (fun _ => 0) :=
        ⟨antitone_const.antitoneOn _,1,1,by simp,by simp,by simp [stretches]⟩
      exact Finset.sum_eq_zero fun i hi => by rw [hh.logarithms_eq (Finset.mem_range.mp hi)]; norm_num
    simp [h₀]
  | succ k ih =>
    obtain ⟨hn,hi⟩ := ih (fun i => X i.succ) (fun i => hx _)
    rw [List.ofFn_succ,List.prod_cons,Fin.sum_univ_succ,Matrix.det_mul]
    exact ⟨mul_ne_zero (hx 0) hn,(stretch_triangle (hx 0) hn).trans
      (add_le_add le_rfl hi)⟩

end Kpz.Profile.UniformColour.Certificate.Angular
