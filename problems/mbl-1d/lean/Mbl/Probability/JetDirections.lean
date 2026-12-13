module

public import Mbl.Probability.JetPhysical

/-!
# Testing arbitrary directions by coordinate derivatives

A mixed derivative in arbitrary directions is a linear combination of
coordinate derivatives of the same order. Its cost is the product of
the ℓ¹ norms of the individual directions. In particular a sparse
change of physical coordinates need not cost any power of the volume.
-/

@[expose] public section
noncomputable section

open Filter Finset
open scoped Topology ContDiff

namespace Mbl.Probability.Jet

variable {E F α I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

theorem word_ofFn (d : α → E) (a : Fin n → α) {f : E → F} {x : E}
    (h : ContDiffAt ℝ n f x) :
    word d f (List.ofFn a) x = iteratedFDeriv ℝ n f x (fun i => d (a i)) := by
  induction n generalizing x with
  | zero => rw [List.ofFn_zero, word, iteratedFDeriv_zero_apply]
  | succ n ih =>
    have hh : word d f (List.ofFn (fun i : Fin n => a i.succ)) =ᶠ[𝓝 x]
        fun y => iteratedFDeriv ℝ n f y (Fin.tail (fun i => d (a i))) := by
      filter_upwards [h.eventually (by simp)] with y hy
      exact ih (fun i => a i.succ) (hy.of_le (by exact_mod_cast Nat.le_succ n))
    rw [List.ofFn_succ, word, (h.differentiableAt_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_self n)).iteratedFDeriv_succ_apply_left']
    exact congrArg (fun A : E →L[ℝ] F => A (d (a 0))) hh.fderiv_eq

theorem mixed_univ (d : Fin n → E) {f : E → F} {x : E}
    (h : ContDiffAt ℝ n f x) :
    mixed d f univ x = iteratedFDeriv ℝ n f x d := by
  rw [mixed, Fin.sort_univ, ← List.ofFn_id]
  exact word_ofFn d id h

variable [Fintype I] [DecidableEq I]

lemma axes_expansion (d : Fin n → I → ℝ) {f : (I → ℝ) → ℝ} {x : I → ℝ}
    (h : ContDiffAt ℝ n f x) :
    mixed d f univ x = ∑ a : Fin n → I, (∏ i, d i (a i)) * mixed (axes a) f univ x := by
  let w (i : Fin n) (j : I) : I → ℝ := d i j • Pi.single j 1
  have hd : (fun i => ∑ j, w i j) = d := by
    funext i j
    simp only [Finset.sum_apply, w, ← Pi.single_smul', smul_eq_mul, mul_one]
    exact Fintype.sum_pi_single j (d i)
  have hh := (iteratedFDeriv ℝ n f x).map_sum (α := fun _ => I) w
  rw [hd] at hh
  rw [mixed_univ d h, hh]
  refine sum_congr rfl fun a _ => ?_
  rw [mixed_univ _ h]
  exact (iteratedFDeriv ℝ n f x).map_smul_univ (fun i => d i (a i)) (axes a)

theorem direction_bound {d : Fin n → I → ℝ} {f : (I → ℝ) → ℝ} {x : I → ℝ} {b : ℝ}
    (h : ContDiffAt ℝ n f x)
    (ht : ∀ a : Fin n → I, |mixed (axes a) f univ x| ≤ b) :
    |mixed d f univ x| ≤ (∏ i, ∑ j, |d i j|) * b := by
  rw [axes_expansion d h, Fintype.prod_sum (κ := fun _ => I) (fun i j => |d i j|), sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun a _ => ?_)
  rw [abs_mul, abs_prod]
  exact mul_le_mul_of_nonneg_left (ht a) (prod_nonneg fun _ _ => abs_nonneg _)

theorem direction_bound_uniform {d : Fin n → I → ℝ} {f : (I → ℝ) → ℝ} {x : I → ℝ} {b K : ℝ}
    (h : ContDiffAt ℝ n f x) (hb : 0 ≤ b)
    (ht : ∀ a : Fin n → I, |mixed (axes a) f univ x| ≤ b)
    (hd : ∀ i, ∑ j, |d i j| ≤ K) :
    |mixed d f univ x| ≤ K ^ n * b := by
  refine (direction_bound h ht).trans (mul_le_mul_of_nonneg_right ?_ hb)
  simpa only [prod_const, card_univ, Fintype.card_fin] using
    prod_le_prod₀ (s := univ) (fun i _ => sum_nonneg fun j _ => abs_nonneg (d i j))
      (fun i _ => hd i)

end Mbl.Probability.Jet
