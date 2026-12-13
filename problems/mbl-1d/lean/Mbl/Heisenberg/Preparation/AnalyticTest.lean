module

public import Mbl.Heisenberg.Preparation.PairBounds
public import Mbl.Heisenberg.Preparation.Projector

/-!
# Holomorphy and the complex bound for the spectral test
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory
open scoped Matrix.Norms.L2Operator

namespace Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A H P B : Mat ι}
    {U : Set ℂ} {M : ℝ} {F G J : ℂ → Mat ι}

lemma det_bound (hm : 0 ≤ M) (h : ∀ i j, ‖A i j‖ ≤ M) :
    ‖A.det‖ ≤ (dim ι * M) ^ Fintype.card ι := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm ι, M ^ Fintype.card ι := by
      refine sum_le_sum fun σ _ => ?_
      rw [norm_mul,norm_prod]
      have ho : ‖(((Equiv.Perm.sign σ:ℤˣ):ℤ):ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he <;> simp [he]
      rw [ho,one_mul,← card_univ,← prod_const]
      exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      unfold dim
      exact_mod_cast Nat.factorial_le_pow _

lemma test_bound [Nonempty ι] (n : ℕ) (hp : ‖P‖ ≤ 2) (hh : ‖H‖ ≤ 1) (hb : ‖B‖ ≤ 1) :
    ‖test n P H B‖ ≤ ((n:ℝ)*n * (10*(dim ι)^2))^(n*n) := by
  have h1 : 1 ≤ dim ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hpow (m : ℕ) : ‖P * H^m‖ ≤ 2 := by
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      ((norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hh))).trans hp)
  have hm (m : ℕ) : ‖trace (P * H^m)‖ ≤ dim ι * 2 :=
    (trace_le _).trans (mul_le_mul_of_nonneg_left (hpow m) (by linarith))
  have hw (m : ℕ) : ‖trace (P * H^m * B)‖ ≤ dim ι * 2 :=
    (trace_le _).trans (mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hb).trans (hpow m)))
      (by linarith))
  unfold test
  refine (det_bound (by positivity : 0 ≤ 10*(dim ι)^2) (fun i j => ?_)).trans_eq ?_
  · simp only [pairs,Matrix.of_apply]
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_sub_le _ _).trans (add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul (hw _) (hm _) (norm_nonneg _) (by positivity)))
        ((norm_mul_le _ _).trans (mul_le_mul (hm _) (hw _) (norm_nonneg _) (by positivity)))))
      (hm _)).trans ?_)
    nlinarith
  · simp [dim]

lemma diff_trace (h : DifferentiableOn ℂ F U) :
    DifferentiableOn ℂ (fun z => trace (F z)) U :=
  DifferentiableOn.fun_sum fun i _ => diff_entry h i i

lemma diff_det (h : DifferentiableOn ℂ F U) :
    DifferentiableOn ℂ (fun z => (F z).det) U := by
  simp only [Matrix.det_apply']
  refine DifferentiableOn.fun_sum fun σ _ => (differentiableOn_const _).mul ?_
  suffices ∀ s : Finset ι, DifferentiableOn ℂ (fun z => ∏ i ∈ s, F z (σ i) i) U from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (diff_entry h (σ i) i).mul ih

lemma diff_test (n : ℕ) (hP : DifferentiableOn ℂ F U) (hH : DifferentiableOn ℂ G U)
    (hB : DifferentiableOn ℂ J U) : DifferentiableOn ℂ (fun z => test n (F z) (G z) (J z)) U := by
  have h₁ (k : ℕ) : DifferentiableOn ℂ (fun z => trace (F z * G z ^ k)) U :=
    diff_trace (hP.mul (hH.pow k))
  have h₂ (k : ℕ) : DifferentiableOn ℂ (fun z => trace (F z * G z ^ k * J z)) U :=
    diff_trace ((hP.mul (hH.pow k)).mul hB)
  unfold test
  apply diff_det
  refine diff_matrix fun i j => ?_
  simp only [pairs,Matrix.of_apply]
  exact (((h₂ _).mul (h₁ _)).sub ((h₁ _).mul (h₂ _))).add (h₁ _)

end Spectral

end Mbl.Heisenberg
