module

public import Kpz.Profile.WaveSchurFirst

/-!
# Identifying every rotated Fourier vector with its continuous representative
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

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

open Axis

variable {b : ℝ → ℕ → ℝ} (h : ScalarFlow b) {x : ℝ}


include h

lemma first_column (hx : 0 ≤ x) : W b x (basis 0) = embed (ground b x) := by
  let d := fun t => W b t (basis 0) - embed (ground b t)
  let A := field (motion b 0)
  let d' := fun t => -b t 1 • d t + A (d t)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt d (d' t) (Ici 0) t := by
    refine ((first_deriv h ht).sub (ground_space_deriv h ht)).congr_deriv ?_
    simp only [d',d,A,smul_sub,map_sub]
    abel
  have hc : ContinuousOn d (Icc 0 x) :=
    fun _ ht => (hd _ ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  have he : d 0 = 0 := by simp [d,start,ground_start]
  have hb (t : ℝ) (ht : t ∈ Ico 0 x) : ‖d' t‖ ≤ (1 + ‖A‖)*‖d t‖ := by
    rw [add_mul,one_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (A.le_opNorm _))
    rw [norm_smul,Real.norm_eq_abs,abs_neg]
    exact mul_le_of_le_one_left (norm_nonneg _) (h.bounded _ ht.1 1)
  exact sub_eq_zero.mp (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hc
    (fun t ht => (hd _ ht.1).mono (Ici_subset_Ici.mpr ht.1)) he hb x ⟨hx,le_rfl⟩)

lemma first_inverse (hx : 0 ≤ x) :
    W b x (basis (-1)) = embed (inverse * ground b x) := by
  rw [← mode_back h,← first_column h hx,← mul_apply_eq_comp,← intertwine_star h hx,
    mul_apply_eq_comp]
  have hz := congrArg (fun v => star (motion b x) v) (shift_zero h hx)
  have hu : motion b x ∈ unitary (Op Space) := by
    rw [← move_shift h hx]
    exact mul_mem (mul_mem (Unitary.star_mem (unitary_W h hx)) (unitary_shift h)) (unitary_W h hx)
  rw [← mul_apply_eq_comp,Unitary.star_mul_self_of_mem hu,one_apply_eq_self] at hz
  rw [← hz]

omit h in
def displayed (a : ℕ → ℝ) (t c : ℝ) (n : ℕ) : Functions × Functions :=
  match n with
  | 0 =>
    let f := c • NormedSpace.exp (t • cosine)
    (f, inverse*f)
  | k+1 =>
    let F := displayed a t c k
    ((radius a k)⁻¹ • (coordinate*F.1+a (k+1) • F.2),
     (radius a k)⁻¹ • (a (k+1) • F.1+inverse*F.2))

omit h in
lemma values (a : ℕ → ℝ) (t c : ℝ) (n : ℕ) (y : Point) :
    ((displayed a t c n).1 y, (displayed a t c n).2 y) = pair a t c (coordinate y) n := by
  induction n with
  | zero =>
    simp only [displayed,pair,ContinuousMap.smul_apply,Complex.real_smul,
      exp_value,ContinuousMap.mul_apply,inverse_apply]
  | succ n ih =>
    rw [displayed,pair,← ih]
    simp only [ContinuousMap.smul_apply,Complex.real_smul,ContinuousMap.add_apply,
      ContinuousMap.mul_apply,inverse_apply,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]

lemma next_inverse (hx : 0 ≤ x) (i : ℕ) :
    star (motion b x) (basis (-(i:ℤ)-1)) =
      radius (b x) i • basis (-((i+1:ℕ):ℤ)-1) - b x (i+1) • basis i := by
  rw [motion,← mode_neg,← map_star,shift_star (b_diag h hx).self (c_diag h hx).self,
    split.block_axis]
  simp [u_std h hx,b_diag h hx _,ContinuousLinearMap.map_smul_of_tower,mode_neg,mode_pos,
    sub_eq_add_neg,add_comm]

theorem columns (hx : 0 ≤ x) (n : ℕ) :
    W b x (basis n) = embed (displayed (b x) x (scale b x) n).1 ∧
    W b x (basis (-(n:ℤ)-1)) = embed (displayed (b x) x (scale b x) n).2 := by
  induction n with
  | zero =>
    rw [displayed]
    exact ⟨first_column h hx,first_inverse h hx⟩
  | succ n ih =>
    have hl := congrArg (W b x) (shift_pos h hx n)
    rw [← mul_apply_eq_comp,intertwine h hx,mul_apply_eq_comp,ih.1,mode_shift h,map_sub,
      ContinuousLinearMap.map_smul_of_tower,ContinuousLinearMap.map_smul_of_tower,ih.2] at hl
    have hr := congrArg (W b x) (next_inverse h hx n)
    rw [← mul_apply_eq_comp,intertwine_star h hx,mul_apply_eq_comp,ih.2,mode_back h,map_sub,
      ContinuousLinearMap.map_smul_of_tower,ContinuousLinearMap.map_smul_of_tower,ih.1] at hr
    have hn := (h.radius_pos hx n).ne'
    rw [displayed]
    simp only [map_add,ContinuousLinearMap.map_smul_of_tower]
    constructor
    · rw [hl,sub_add_cancel,inv_smul_smul₀ hn]
      simp only [Nat.cast_add,Nat.cast_one]
    · rw [hr,add_sub_cancel,inv_smul_smul₀ hn]

end Kpz.Profile.Schur.HalfLine
