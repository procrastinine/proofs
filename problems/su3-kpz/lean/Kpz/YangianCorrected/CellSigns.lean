import Kpz.YangianCorrected.CellMemory

/-!
# Alternation estimates for the first few coefficients

The leading term of a transfer is independent of all choices at the
cuts. Every local correction to a charge depends on at most one
choice. Thus two or more cuts cancel the entire correction.
-/

noncomputable section

namespace Kpz.Yangian.Corrected.CellWord

open Window
variable {A : Type*} [NormedRing A] [StarRing A] {d l k n : ℕ}


variable {B : Type*} [AddCommGroup B]

lemma signed_constant (n : ℕ) (x : B) :
    ∑ b, coefficient n b • x = if n = 0 then x else 0 := by
  rw [← Finset.sum_smul,coefficient_sum]
  split <;> simp

lemma signed_bound {D : Type*} [NormedAddCommGroup D] {E : ℝ} {f : (Fin n → Bool) → D} (he : ∀ i, ‖f i‖ ≤ E) :
    ‖∑ i, coefficient n i • f i‖ ≤ 2^n * E := by
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum (g:=fun _ => E) ?_).trans_eq ?_)
  · intro i _
    rcases (abs_eq (by norm_num : (0:ℤ) ≤ 1)).mp (coefficient_abs n i) with h|h <;>
      simpa [h] using he i
  · simp

lemma signed_error {D : Type*} [NormedAddCommGroup D] {E : ℝ} {f : (Fin n → Bool) → D} {x : D}
    (he : ∀ i, ‖f i - x‖ ≤ E) :
    ‖(∑ i, coefficient n i • f i) - (if n = 0 then x else 0)‖ ≤ 2^n * E := by
  rw [← signed_constant,← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  exact signed_bound he

lemma signed_cons (n : ℕ) (f : (Fin (n+1) → Bool) → B) :
    ∑ i, coefficient (n+1) i • f i =
      ∑ i, coefficient n i • (f (Fin.cons true i) - f (Fin.cons false i)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp
    (fun i => coefficient (n+1) i • f i),Fintype.sum_prod_type,Fintype.sum_bool,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [coefficient,sub_eq_add_neg]

theorem signed_memory {c : List ℕ} (hc : 2 ≤ c.length) (j : ℕ) (f : ℕ → B) :
    ∑ i, coefficient c.length i • f (memory d k c i j) = 0 := by
  match c with
  | [] | [_] => simp at hc
  | n::m::c =>
    simp only [List.length_cons,signed_cons]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hj : j < k+n
    · simp [memory,hj]
    · simp [memory,hj]

end Kpz.Yangian.Corrected.CellWord

