import Kpz.Profile.ScatterMomentLag

/-!
# The single unresolved separation in the current correlation

One application of the conservation law expresses the difference of
the two nearest coefficients as a product of local increments. Its norm
is bounded independently of the rectangular representation.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate Kpz.Setting
open Kpz.LaxFamily Kpz.Fibre
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Optical
open Scatter Scatter.RectangleModule Cut Cut.Contact Cut.Innovation

variable {n d a s : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d}
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (R : RectangleModule ι d a s) (hS : IsDefiningSU S) (ha₁ : 1 ≤ a) (ha : a < d)
  {q : Matrix (Fin d) (Fin d) ℂ}

theorem rowLoss_range (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (u v : ℝ) :
    rowLoss R hS ha₁ ha q u v ∈ Set.Icc 0 (2 * rowVariance d a s) := by
  have hχ := chi_pos hh h₀
  unfold rowLoss
  refine ⟨by positivity,(div_le_iff₀ hχ).mpr ?_⟩
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (cut R S hS ha₁ ha q u)
    (cut R S hS ha₁ ha q v)) 2
  rw [cut_norm S hS R ha₁ ha hh ht,cut_norm S hS R ha₁ ha hh ht] at h
  nlinarith [action_norm R ha S.two_le hh ht]

lemma rowLag_difference (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (u v : ℝ) :
    ‖rowLag R hS ha₁ ha q u v 0 - rowLag R hS ha₁ ha q u v 1‖ ≤ 6 := by
  let A := R.realGate S hS ha.le ha₁ u
  let B := R.realGate S hS ha.le ha₁ v
  let Y := A.Trow (jv q 0) - jv q 0
  let X := B.Trow (qv q 1) - qv q 1
  have he : cut R S hS ha₁ ha q v - Sh 1 (cut R S hS ha₁ ha q v) = X := by
    rw [cut,←bn_translate]
    unfold X B
    rw [Gate.Trow_qv _ (row_charge R hS ha₁ ha hh ht v),sub_self]
    abel
  have hχ := chi_pos hh h₀
  have hY : ‖Y‖ ^ 2 ≤ 8 * chi q := by
    have h := (norm_sub_le (A.Trow (jv q 0)) (jv q 0)).trans
      (add_le_add_left (A.norm_Trow_apply_le _) _)
    have hj := congrArg Complex.re (inner_jv_jv_self hh ht 0)
    rw [Complex.ofReal_re,re_inner_self] at hj
    unfold Y
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2]
  have hX : ‖X‖ ^ 2 ≤ 4 * chi q := by
    have h := (norm_sub_le (B.Trow (qv q 1)) (qv q 1)).trans
      (add_le_add_left (B.norm_Trow_apply_le _) _)
    have hq := congrArg Complex.re (inner_qv_qv_self hh 1)
    rw [Complex.ofReal_re,re_inner_self] at hq
    unfold X
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2]
  rw [rowLag,rowLag,←mul_sub,←inner_sub_right,Sh_zero,he,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hχ,inv_mul_le_iff₀ hχ]
  refine (norm_inner_le_norm Y X).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (mul_le_mul hY hX (sq_nonneg _) (by positivity)).trans (by nlinarith [sq_nonneg (chi q)])

omit [NeZero d] in
lemma slope_variance_bound (hd : 2 ≤ d) (ha₁ : 1 ≤ a) (ha : a ≤ d) (hs : 1 ≤ s) (u : ℝ) :
    |2*u/rowDenom a s u^2| * rowVariance d a s ≤ 4*d := by
  have hw := rowDenom_ge ha₁ hs u
  have hw' : u^2 ≤ rowDenom a s u := le_add_of_nonneg_right (sq_nonneg _)
  have hu : |u| ≤ rowDenom a s u := by
    nlinarith [sq_abs u,sq_nonneg (|u|-1)]
  have hγ : rowVariance d a s ≤ 2 * rowDenom a s u * d := by
    unfold rowVariance
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine (traceFactor_le hd ha le_rfl (by exact_mod_cast hs)).trans ?_
    unfold rowDenom halfWidth
    nlinarith [sq_nonneg (a:ℝ),sq_nonneg u,show 0 ≤ (a:ℝ)*s by positivity]
  refine (mul_le_mul_of_nonneg_left hγ (abs_nonneg _)).trans ?_
  rw [abs_div,abs_of_nonneg (sq_nonneg (rowDenom a s u)),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hp : 0 < rowDenom a s u := by linarith
  calc
    _ ≤ 2*rowDenom a s u/rowDenom a s u^2*(2*rowDenom a s u*d) := by gcongr
    _ = _ := by field_simp; norm_num

theorem rowLag_zero_bound (hP : S.h = swapM) (hs : 1 ≤ s) (hh : qᴴ = q)
    (h₀ : q ≠ 0) (ht : trace q = 0) (u v : ℝ) :
    ‖rowLag R hS ha₁ ha q u v 0‖ ≤ 6 + 4*d := by
  refine (norm_le_norm_sub_add _ (rowLag R hS ha₁ ha q u v 1)).trans
    (add_le_add (rowLag_difference R hS ha₁ ha hh h₀ ht u v) ?_)
  have h := rowLag_pos R hS ha₁ ha hP hh h₀ ht u v 0
  rw [Nat.cast_zero,zero_add,pow_zero,one_mul] at h
  rw [h,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    (slope_variance_bound S.two_le ha₁ ha.le hs v)
  obtain ⟨hl,hu⟩ := rowLoss_range R hS ha₁ ha hh h₀ ht u v
  rw [abs_le]
  constructor <;> linarith

end Kpz.Profile.Optical
