module

public import Quench.Potts.Torus.LineExpWindow

/-!
# An exponential moment from the variance on a column

After shortening the marked direction by the power inequality,
rotation leaves a single marked row. The cost for shortening
the other period is then bounded at every fixed aspect ratio.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus

open Filter Topology Heat Real
variable {C : Type*} [Fintype C] [DecidableEq C] {n m k j h L : ℕ}
  {l d Z ζ s : ℝ} {P : Bulk l} {f : C → ℝ}

variable {A : ℕ → ℝ} {B γ : ℝ}

def lineSD (A : ℕ → ℝ) (n : ℕ) := √(A n) * (n:ℝ)

theorem lineSD_pos (hA : ∀ n, 0 < n → 0 < A n) (hn : 0 < n) : 0 < lineSD A n :=
  mul_pos (Real.sqrt_pos_of_pos (hA n hn)) (by positivity)

theorem line_contraction (hA : ∀ n, 0 < n → 0 < A n)
    (hB : ∀ j n : ℕ, 0 < j → j ≤ n → A j ≤ B * ((n:ℝ)/j)^γ * A n) (hg : γ < 2) :
    ∃ K : ℕ, 1 < K ∧ ∀ n : ℕ, K ≤ n →
      ∃ j : ℕ, 0 < j ∧ j < n ∧ n ≤ 2*K*j ∧ lineSD A j ≤ lineSD A n / 2 := by
  let D := fun n => A n / (n:ℝ)^2
  have hD (n : ℕ) (hn : 0 < n) : 0 < D n := div_pos (hA n hn) (by positivity)
  have he (n : ℕ) (hn : 0 < n) : volumeSD D n = lineSD A n := by
    rw [volumeSD,lineSD,show D n = A n / (n:ℝ)^2 from rfl,Real.sqrt_div (hA n hn).le,
      Real.sqrt_sq (by positivity)]
    field_simp
  have h (j n : ℕ) (hj : 0 < j) (hn : j ≤ n) :
      D j ≤ B * ((n:ℝ)/j)^(γ+2) * D n := by
    have hp := hj.trans_le hn
    refine (div_le_div_of_nonneg_right (hB j n hj hn) (by positivity : 0 ≤ (j:ℝ)^2)).trans_eq ?_
    rw [Real.rpow_add (by positivity : 0 < (n:ℝ)/j),Real.rpow_two]
    unfold D
    field_simp
  obtain ⟨K,hK,h⟩ := contraction hD h (by linarith)
  refine ⟨K,hK,fun n hn => ?_⟩
  obtain ⟨j,hj,h₀,h₁,h₂⟩ := h n hn
  rw [he j hj,he n (hj.trans h₀)] at h₂
  exact ⟨j,hj,h₀,h₁,h₂⟩

def lineField (P : Bulk l) (f : C → ℝ) (A : ℕ → ℝ) (n : ℕ) (s : ℝ) :=
  columnField P f n n (s / lineSD A n)

theorem lineField_eq [NeZero n] (P : Bulk l) (f : C → ℝ) (A : ℕ → ℝ) (s : ℝ) :
    lineField P f A n s = rectField P f n n n 1 (s / √(A n)) := by
  rw [lineField,rect_column,lineSD,div_div]

theorem lineField_value [NeZero n] (P : Bulk l) (f : C → ℝ) (A : ℕ → ℝ) (s : ℝ) :
    lineField P f A n s = Laplace.value (weight (scale P) (bond l))
      (fun x : Fin n → Fin n → C => sample n (sample 1 f) x / √(A n)) s := by
  rw [lineField_eq,rectField_eq,Laplace.value]
  simp only [div_mul_eq_mul_div,mul_div_assoc]

variable [Nonempty C] (D : Calibrated C P)
include D

theorem column_square [NeZero j] [NeZero n] (f : C → ℝ) (t : ℝ)
    (hZ : 1 ≤ Z) (ht : columnField P f j j t ≤ Z)
    (hj : j ≤ n) (hu : n ≤ L * j) :
    columnField P f n n t ≤ (exp (penalty C * L)*Z) ^ (L+1) := by
  have he : columnField P f n j t ≤ exp (penalty C * L)*Z := by
    have hj' := NeZero.pos j
    have hh := rectField_shorten (n := j) D f j (t*j) Nat.one_pos hj' hj
    rw [rectField_swap (m := n),rectField_swap (m := j) (j := 1),rect_column,
      rect_column,mul_div_cancel_right₀ _ (by positivity)] at hh
    have hp : growth C P j ^ (n-j) ≤ exp (penalty C * L) := by
      refine (growth_upper D hj' _).trans (exp_le_exp.mpr ?_)
      rw [div_le_iff₀ (by positivity),mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.sub_le n j).trans hu)
        (penalty_nonneg _)
    exact hh.trans ((mul_le_mul_of_nonneg_left ht (pow_nonneg (growth_pos D j).le _)).trans
      (mul_le_mul_of_nonneg_right hp (zero_le_one.trans hZ)))
  have hp : 1 ≤ exp (penalty C * L)*Z :=
    one_le_mul_of_one_le_of_one_le (one_le_exp (mul_nonneg (penalty_nonneg _) (by positivity))) hZ
  rw [columnField_eq] at he ⊢
  exact (gram n _ (bond_dual D)).extend_exponential (fun y => t * f (y 0)) hp he hj hu

theorem column_exponential (H : TorusBound C P) (hA : ∀ n, 0 < n → 0 < A n)
    (hf : ∀ n : ℕ, ∀ [NeZero n], (∑ x : Fin n → Fin n → C,
      weight (scale P) (bond l) x * sample n (sample 1 f) x ^ 2) ≤ A n)
    (hB : ∀ j n : ℕ, 0 < j → j ≤ n → A j ≤ B * ((n:ℝ)/j)^γ * A n) (hg : γ < 2) :
    ∃ s M : ℝ, 0 < s ∧ 0 < M ∧ ∀ n, 0 < n →
      lineField P f A n s ≤ M ∧ lineField P f A n (-s) ≤ M := by
  obtain ⟨U,hu,hU⟩ := square_bounded D H
  obtain ⟨K,hK,h⟩ := line_contraction hA hB hg
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt ((exp (penalty C * ↑(2*K))* (U+1))^(2*K+1))
    (show 1 < U+1 by linarith)
  apply Laplace.iterate (K := K) (L := L+1) _ hu (by positivity)
  · intro n hn
    let : NeZero n := ⟨hn.ne'⟩
    rw [lineField_value]
    have hh := hU n hn
    rw [unmarked_eq] at hh
    simpa [Laplace.value] using hh
  · intro n hn
    let : NeZero n := ⟨hn.ne'⟩
    have he : Continuous (lineField P f A n) := by
      unfold lineField
      simp only [columnField_eq]
      fun_prop
    exact he.continuousAt
  · intro n hn s t M ht hp hm
    let : NeZero n := ⟨hn.ne'⟩
    simp only [lineField_value] at hp hm ⊢
    refine Laplace.small_field _ _ (weight_nonneg _ (bond_dual D) (bond_pos D.ang D.acute))
      ?_ ht hp hm
    simp only [div_pow,Real.sq_sqrt (hA n hn).le,← mul_div_assoc,← sum_div]
    exact (div_le_one (hA n hn)).mpr (hf n)
  intro n hn hk s
  obtain ⟨j,hj,hjn,hu',hc⟩ := h n hk
  have hv := lineSD_pos hA hn
  have hw := lineSD_pos hA hj
  refine ⟨j,hj,hjn,s / lineSD A n * lineSD A j,?_,?_⟩
  · rw [abs_mul,abs_div,abs_of_pos hv,abs_of_pos hw]
    refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ |s| / lineSD A n)).trans ?_
    rw [← mul_div_assoc,div_mul_cancel₀ _ hv.ne']
  intro he
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero j := ⟨hj.ne'⟩
  rw [lineField,mul_div_cancel_right₀ _ hw.ne'] at he
  exact (column_square D f _ (by linarith : 1 ≤ U+1) he hjn.le hu').trans
    (hL.le.trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ L)))

end Quench.Potts.SpinTorus
