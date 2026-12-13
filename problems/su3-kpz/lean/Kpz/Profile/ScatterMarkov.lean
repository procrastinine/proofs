import Kpz.Profile.ScatterGauss

/-!
# A polynomial Lipschitz estimate

The sum of the N nonconstant harmonics gives the cubic bound in
the degree used below. The result applies to complex coefficients
and scales inversely with the length of the interval.
-/

noncomputable section

open Polynomial Real Finset Set

namespace Kpz.Profile.Scatter

variable {n : ℕ} {f : ℝ → ℂ} {B a b x y : ℝ}

namespace Cosine

lemma expansion_bound (h : PolyBound n f)
    (hb : ∀ x ∈ Icc (-1:ℝ) 1, ‖f x‖ ≤ B) (x y : ℝ) :
    ‖f (cos x) - f (cos y)‖ ≤ 2*B*((n:ℝ)+1)^3*|cos x - cos y| := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0 (by simp))
  obtain ⟨c,he⟩ := expansion h
  let C := 2*B*((n:ℝ)+1)^2*|cos x - cos y|
  have ht (i : ℕ) (hi : i ∈ range (n+1)) :
      ‖c i * wave i x - c i * wave i y‖ ≤ C := by
    rcases eq_or_ne i 0 with h0|h0
    · subst i
      simp only [wave,Nat.cast_zero,zero_mul,sub_self,norm_zero]
      unfold C
      positivity
    have hin : (i:ℝ) ≤ n+1 := by exact_mod_cast (mem_range.mp hi).le
    have hc := coefficient (mem_range.mp hi) h0 he hb
    rw [← mul_sub, norm_mul]
    calc
      _ ≤ 2*B * ((i:ℝ)^2 * |cos x - cos y|) :=
        mul_le_mul hc (wave_sub _ _ _) (norm_nonneg _) (by positivity)
      _ ≤ C := by
        dsimp only [C]
        rw [← mul_assoc]
        gcongr
  simp only [he, ← sum_sub_distrib]
  refine ((norm_sum_le _ _).trans (sum_le_sum ht)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  dsimp only [C]
  ring

end Cosine

namespace PolyBound

lemma lipschitz_unit (h : PolyBound n f)
    (hb : ∀ x ∈ Icc (-1:ℝ) 1, ‖f x‖ ≤ B)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖f x - f y‖ ≤ 2*B*((n:ℝ)+1)^3*|x - y| := by
  simpa only [cos_arccos hx.1 hx.2,cos_arccos hy.1 hy.2] using
    Cosine.expansion_bound h hb (arccos x) (arccos y)

lemma affine (h : PolyBound n f) (a b : ℝ) : PolyBound n (fun t => f (a + b*t)) := by
  obtain ⟨P,hP,he⟩ := h
  let Q : ℂ[X] := C (a:ℂ) + C (b:ℂ) * X
  have hQ : Q.natDegree ≤ 1 := natDegree_add_le _ _ |>.trans (max_le (by simp)
    (natDegree_mul_le.trans (by simp)))
  refine ⟨P.comp Q, ?_, ?_⟩
  · rw [natDegree_comp]
    exact (Nat.mul_le_mul hP hQ).trans_eq (mul_one _)
  intro t
  dsimp only
  rw [eval_comp,← he]
  simp [Q]

lemma lipschitz_closed (h : PolyBound n f) (hab : a < b)
    (hb : ∀ x ∈ Icc a b, ‖f x‖ ≤ B) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖f x - f y‖ ≤ 4*B*((n:ℝ)+1)^3*|x-y|/(b-a) := by
  let c := (a+b)/2
  let r := (b-a)/2
  have hr : 0 < r := by unfold r; linarith
  have hf : ∀ t ∈ Icc (-1:ℝ) 1, ‖f (c+r*t)‖ ≤ B := by
    intro t ht
    apply hb
    have hlo := mul_le_mul_of_nonneg_left ht.1 hr.le
    have hhi := mul_le_mul_of_nonneg_left ht.2 hr.le
    dsimp [c,r] at *
    constructor <;> linarith
  have hi (t : ℝ) (ht : t ∈ Icc a b) : (t-c)/r ∈ Icc (-1:ℝ) 1 := by
    rw [Set.mem_Icc, le_div_iff₀ hr,div_le_iff₀ hr]
    dsimp [c,r]
    constructor <;> linarith [ht.1,ht.2]
  have he := (h.affine c r).lipschitz_unit hf (hi _ hx) (hi _ hy)
  rw [mul_div_cancel₀ _ hr.ne',mul_div_cancel₀ _ hr.ne',add_sub_cancel,
    add_sub_cancel,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hr] at he
  refine he.trans_eq ?_
  unfold r
  field_simp [sub_ne_zero.mpr hab.ne']
  ring

end PolyBound

end Kpz.Profile.Scatter
