import Kpz.ThermalCurrent.VertexReachCompact

/-!
# Exponential decay of the nonscalar register weight

A block which loses a fixed fraction of the register weight works
at any depth, since later steps ignore the scalar part.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Lax Kpz.ThermalTransport.Auxiliary
open Filter Topology

namespace Reach

variable {ι : Type} {A : ι → Mat α} {g : ι → ℕ} {R : Gate α d}
    {n m : ℕ} {X Y : Mat α}

open Kpz.Profile.Scatter.Gap
variable [Nonempty α] [NeZero d]

omit [Nonempty α] [NeZero d] in
lemma cost_zero (R : Gate α d) (n : ℕ) : cost R n 0 = 0 := by
  induction n with
  | zero => simp [cost,ntr,hn]
  | succ n ih => simp [cost_succ,ih]

omit [Nonempty α] [NeZero d] in
lemma cost_nonneg (R : Gate α d) (n : ℕ) (X : Mat α) : 0 ≤ cost R n X := by
  induction n generalizing X with
  | zero => exact sq_nonneg _
  | succ n ih =>
    rw [cost_succ]
    exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ih _) (by positivity)

omit [NeZero d] in
lemma loss_after {k : ℕ} {θ : ℝ} (hl : ∀ X, cost R k X ≤ θ * hn X ^ 2)
    (n : ℕ) (X : Mat α) : cost R (k+n) X ≤ θ * cost R n X := by
  induction n generalizing X with
  | zero =>
    rw [Nat.add_zero,← cost_shift R k X (ntr X)]
    exact hl _
  | succ n ih =>
    rw [← Nat.add_assoc,cost_succ,cost_succ R n,mul_div_assoc']
    simp only [Finset.mul_sum]
    exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => sum_le_sum fun _ _ => ih _)
      (by positivity)

theorem decay (hv : invisible R = ⊥) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ (n : ℕ) (X : Mat α),
      cost R n X ≤ (K * Real.exp (-(c*n)))^2 * hn X ^ 2 := by
  obtain ⟨k,θ,hp,hθ,hk⟩ := finite_loss hv
  let b : ℕ := k+1
  let c := -Real.log θ / (b:ℝ)
  have hb : 0 < (b:ℝ) := by unfold b; positivity
  have hc := div_pos (neg_pos.mpr (Real.log_neg hp hθ)) hb
  have he : Real.exp (-(c*b)) = θ := by
    rw [show c * (b:ℝ) = -Real.log θ from div_mul_cancel₀ _ hb.ne',neg_neg,Real.exp_log hp]
  refine ⟨c/2,Real.sqrt (θ⁻¹),by exact half_pos hc,by positivity,fun n X => ?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity),sq (Real.exp _),← Real.exp_add,
    show -(c/2*(n:ℝ)) + -(c/2*n) = -(c*n) by ring]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n b with hn | hn
    · have hs : 1 ≤ θ⁻¹ * Real.exp (-(c*n)) := by
        rw [le_inv_mul_iff₀ hp,mul_one]
        refine he.symm.le.trans (Real.exp_le_exp.mpr ?_)
        exact neg_le_neg (mul_le_mul_of_nonneg_left (by exact_mod_cast hn.le) hc.le)
      exact (cost_le _ _ _).trans (le_mul_of_one_le_left (sq_nonneg _) hs)
    · let m := n-b
      have hm : b + m = n := Nat.add_sub_of_le hn
      have hl : m < n := by dsimp [m,b]; omega
      have hj := (loss_after hk m X).trans (mul_le_mul_of_nonneg_left (ih m hl) hp.le)
      rw [← hm]
      push_cast
      rw [mul_add,neg_add,Real.exp_add,he]
      exact hj.trans_eq (by ring)

end Reach
end Kpz.ThermalCurrent
