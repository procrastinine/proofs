module

public import Quench.Potts.Torus.SquareContract
public import Quench.Matrices.SquareIteration

/-!
# Uniform exponential tails on the scale of square fluctuations

The proof works for any calibrated transfer and any positive
normalizing sequence which controls the square moments and has
growth exponent below four when the length decreases.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.SpinTorus

open Heat Real
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] {l : ℝ} {P : Bulk l}
    {n j : ℕ} {A : ℕ → ℝ} {B γ : ℝ} {f : C → ℝ}

def fieldSum (P : Bulk l) (f : C → ℝ) (A : ℕ → ℝ) (n : ℕ) (s : ℝ) :=
  fullField P f n n (s / volumeSD A n)

def fluctuation (f : C → ℝ) (A : ℕ → ℝ) (j : ℕ) [NeZero n]
    (x : Fin n → Fin n → C) := sample j (sample j f) x / √(A j)

theorem marked_value [NeZero n] (P : Bulk l) (f : C → ℝ) (A : ℕ → ℝ) (s : ℝ) :
    marked P f n n j (s / √(A j)) = Laplace.value (weight (scale P) (bond l))
      (fluctuation (n := n) f A j) s := by
  rw [marked_eq, Laplace.value]
  simp only [fluctuation,div_mul_eq_mul_div,mul_div_assoc]

theorem fluctuation_second [NeZero n] (P : Bulk l) (f : C → ℝ) (A : ℕ → ℝ)
    (hj : j ≤ n) (ha : 0 < A j) :
    ∑ x : Fin n → Fin n → C, weight (scale P) (bond l) x * (fluctuation f A j x)^2 =
      moment P f n n j / A j := by
  rw [moment_eq, block_sum _ _ _ hj]
  simp only [fluctuation,div_pow,Real.sq_sqrt ha.le,← mul_div_assoc,sum_div]

theorem fieldSum_marked [NeZero n] (P : Bulk l) (f : C → ℝ) (A : ℕ → ℝ) (s : ℝ) :
    fieldSum P f A n s = marked P f n n n (s / √(A n)) := by
  rw [fieldSum, marked_full, volumeSD, div_div]

theorem fieldSum_value [NeZero n] (P : Bulk l) (f : C → ℝ) (A : ℕ → ℝ) (s : ℝ) :
    fieldSum P f A n s =
      Laplace.value (weight (scale P) (bond l)) (fluctuation (n := n) f A n) s := by
  rw [fieldSum_marked,marked_value]

theorem fieldSum_zero [NeZero n] (P : Bulk l) (f : C → ℝ) (A : ℕ → ℝ) :
    fieldSum P f A n 0 = unmarked C (scale P) (bond l) n n := by
  rw [fieldSum_value, unmarked_eq]
  simp [Laplace.value]

theorem fieldSum_continuous (P : Bulk l) (f : C → ℝ) (A : ℕ → ℝ) (n : ℕ) :
    Continuous (fieldSum P f A n) := by
  unfold fieldSum fullField
  fun_prop

variable [Nonempty C] (D : Calibrated C P)
include D

theorem exponential (H : TorusBound C P) (hA : ∀ n, 0 < n → 0 < A n)
    (hf : ∀ n, 0 < n → meanSpin P f n ≤ A n)
    (hB : ∀ j n : ℕ, 0 < j → j ≤ n → A j ≤ B * ((n:ℝ)/j)^γ * A n)
    (hg : γ < 4) :
    ∃ s M : ℝ, 0 < s ∧ 0 < M ∧ ∀ n, 0 < n →
      fieldSum P f A n s ≤ M ∧ fieldSum P f A n (-s) ≤ M := by
  obtain ⟨U,hu,hU⟩ := square_bounded D H
  obtain ⟨K,hK,h⟩ := contraction hA hB hg
  apply Laplace.iterate (K := K) (L := (2*K+1)*(2*K+1)) _ hu (by positivity)
  · intro n hn
    let : NeZero n := ⟨hn.ne'⟩
    rw [fieldSum_zero]
    exact hU n hn
  · exact fun n _ => (fieldSum_continuous P f A n).continuousAt
  · intro n hn s t M ht hp hm
    let : NeZero n := ⟨hn.ne'⟩
    simp only [fieldSum_value] at hp hm ⊢
    refine Laplace.small_field _ _ (weight_nonneg _ (bond_dual D) (bond_pos D.ang D.acute))
      ?_ ht hp hm
    rw [fluctuation_second _ _ _ le_rfl (hA n hn)]
    exact (div_le_one (hA n hn)).2 (hf n hn)
  intro n hn hkn s
  obtain ⟨j,hj,hjn,hk,hc⟩ := h n hkn
  have hv := volumeSD_pos hA hn
  have hw := volumeSD_pos hA hj
  refine ⟨j,hj,hjn,s / volumeSD A n * volumeSD A j,?_,?_⟩
  · rw [abs_mul,abs_div,abs_of_pos hv,abs_of_pos hw]
    refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ |s| / volumeSD A n)).trans ?_
    rw [← mul_div_assoc,div_mul_cancel₀ _ hv.ne']
  intro he
  rw [fieldSum, mul_div_cancel_right₀ _ hw.ne'] at he
  exact full_square D f _ (by linarith : 1 ≤ U+1) he hj hjn.le hk

end Quench.Potts.SpinTorus
end
