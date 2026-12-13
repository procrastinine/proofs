module

public import Quench.Potts.Torus.SquareReach

/-!
# A finite lower bound for the three-colour susceptibility

On any rectangular torus the sum of connections to the even vertices
is at least one tenth of the shorter period. Dividing by the area gives
a lower bound by the inverse longer period for the second moment of
the mean spin. The statement includes all positive circumferences.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus

open FK Three.Slit
open Three (Colour)

variable {m n : ℕ} [NeZero m] [NeZero n]

omit [NeZero m] [NeZero n] in
theorem self_probability (C : Type*) [Fintype C] [Nonempty C]
    (m n : ℕ) [NeZero m] [NeZero n] :
    prob C (even (0 : Fin m) (0 : Fin n)) = 1 := by
  let P := (grid m n).model C
  rw [prob,Model.prob,← P.mean_const ⊥ univ 1]
  refine P.mean_congr _ _ fun ω _ => ?_
  exact ite_eq_left ((⊥ ⊔ links P.ends ω : Setoid (Vertex m n)).refl' _)

theorem even_probability (i : Fin m) (j : Fin n) :
    prob Colour (even i j) ∈ Set.Icc (0:ℝ) 1 :=
  ((grid m n).model Colour).prob_mem _ _ _

theorem even_sum :
    (min m n : ℕ) ≤ (10:ℝ) * ∑ i : Fin m, ∑ j : Fin n, prob Colour (even i j) := by
  let z := ∑ i : Fin m, ∑ j : Fin n, prob Colour (even i j)
  have h₀ : 1 ≤ z := by
    rw [← self_probability Colour m n]
    refine le_trans (single_le_sum (s := univ) (f := fun j : Fin n =>
      prob Colour (even (0 : Fin m) j)) (fun _ _ => (even_probability _ _).1) (mem_univ 0)) ?_
    exact single_le_sum (s := univ) (f := fun i : Fin m =>
      ∑ j : Fin n, prob Colour (even i j))
      (fun _ _ => sum_nonneg (fun _ _ => (even_probability _ _).1)) (mem_univ 0)
  change (↑(min m n) : ℝ) ≤ 10*z
  let L := (min m n-1)/2
  have hm := NeZero.pos m
  have hn := NeZero.pos n
  have he : (L:ℝ)*R ≤ (2+R)*z := even_bound (by unfold L; omega) (by unfold L; omega)
  rcases le_or_gt (min m n) 2 with h|h
  · have hu : (↑(min m n):ℝ) ≤ 2 := by exact_mod_cast h
    linarith
  have hl : (↑(min m n):ℝ) ≤ 4*L := by
    exact_mod_cast (show min m n ≤ 4*L by unfold L; omega)
  apply (mul_le_mul_iff_left₀ R_pos).mp
  have hr : 4*(2+R) ≤ 10*R := by linarith [R_bounds.1]
  linarith [mul_le_mul_of_nonneg_right hl R_pos.le,
    mul_le_mul_of_nonneg_right hr (zero_le_one.trans h₀)]

theorem mean_probability :
    1 / (10 * (max m n : ℕ) : ℝ) ≤
      (∑ i : Fin m, ∑ j : Fin n, prob Colour (even i j)) / (m*n:ℝ) := by
  have hm := NeZero.pos m
  have hn := NeZero.pos n
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have h := mul_le_mul_of_nonneg_right (even_sum (m := m) (n := n))
    (Nat.cast_nonneg (α := ℝ) (max m n))
  have hw : min m n * max m n = m*n := by
    rcases le_total m n with h|h
    · rw [min_eq_left h,max_eq_right h]
    rw [min_eq_right h,max_eq_left h,Nat.mul_comm]
  rw [← Nat.cast_mul, hw, Nat.cast_mul] at h
  exact h.trans_eq (by ring)

theorem susceptibility_lower {a r : ℝ} (ha : 0 < a) (hq : q Colour * r^2 = 1)
    (hr : 0 < r) {f : Colour → ℝ} (hf : ∑ c, f c = 0) :
    unmarked Colour a r n m * spinVariance f / (10 * (max m n : ℕ) : ℝ) ≤
      susceptibility a r f n m := by
  rw [susceptibility_prob a hq hr hf, ← mul_one_div]
  exact mul_le_mul_of_nonneg_left mean_probability
    (mul_nonneg (unmarked_pos Colour ha hq hr).le
      (div_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) (Nat.cast_nonneg _)))

theorem susceptibility_upper {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
    {a r : ℝ} (ha : 0 < a) (hq : q C * r^2 = 1) (hr : 0 < r)
    {f : C → ℝ} (hf : ∑ c, f c = 0) :
    susceptibility a r f n m ≤ unmarked C a r n m * spinVariance f := by
  rw [susceptibility_prob a hq hr hf]
  refine mul_le_of_le_one_right (mul_nonneg (unmarked_pos C ha hq hr).le
    (div_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) (Nat.cast_nonneg _))) ?_
  have hm := NeZero.pos m
  have hn := NeZero.pos n
  rw [div_le_one (by positivity)]
  have h := sum_le_sum (s := univ) fun i : Fin m => fun _ =>
    sum_le_sum (s := univ) fun j : Fin n => fun _ =>
      (((grid m n).model C).prob_mem ⊥ univ (even 0 0,even i j)).2
  simpa only [prob,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using h

theorem susceptibility_unit (n : ℕ) [NeZero n] {a r : ℝ} (ha : 0 < a)
    (hq : q Colour * r^2 = 1) (hr : 0 < r) {f : Colour → ℝ}
    (hf : ∑ c, f c = 0) (hu : spinVariance f = 1) :
    susceptibility a r f n n / unmarked Colour a r n n ∈ Set.Icc (1/(10*n : ℝ)) 1 := by
  have he := susceptibility_lower (m := n) (n := n) ha hq hr hf
  have ht := susceptibility_upper (m := n) (n := n) ha hq hr hf
  rw [hu,mul_one,max_self] at he
  rw [hu,mul_one] at ht
  rw [Set.mem_Icc, le_div_iff₀ (unmarked_pos _ ha hq hr), div_le_one (unmarked_pos _ ha hq hr)]
  exact ⟨by rwa [one_div,inv_mul_eq_div],ht⟩

end Quench.Potts.SpinTorus
