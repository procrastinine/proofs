import Kpz.Fluctuation.SpinStep

/-!
# A bound independent of the incoming register

The loss from using two different incoming spins is measured by
the sum of their squared distances in the normalized trace. Its
recursion gives an inverse length bound with no dependence on the
initial distance.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]

open Kpz.Profile.Scatter

theorem inverse_length {D : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hD : ∀ n, 0 ≤ D n)
    (h : ∀ n, D (n+1) + c * D n ^ 2 ≤ D n) (n : ℕ) : (n:ℝ)*c*D n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := h n
    have hp : 0 ≤ 1 - c * D n := by
      rcases (hD n).eq_or_lt with he|ht
      · rw [← he]; simp
      refine nonneg_of_mul_nonneg_left ?_ ht
      nlinarith [hD (n+1)]
    rw [Nat.cast_succ]
    have h₁ := mul_le_mul_of_nonneg_left (show D (n+1) ≤ D n - c * D n^2 by linarith)
      (show 0 ≤ ((n:ℝ)+1)*c by positivity)
    exact h₁.trans (by nlinarith [mul_nonneg hp (sub_nonneg.mpr ih),sq_nonneg (c*D n)])

variable {β : Type} [Fintype β] [DecidableEq β] [Nonempty β]
  {G : Gate α d} {X : Colours α d} {z : ℂ}
  (f g : Mat α →ₐ[ℂ] Mat β) (hf : ∀ A, (f A)ᴴ = f Aᴴ) (hg : ∀ A, (g A)ᴴ = g Aᴴ)

def after (G : Gate α d) (n : ℕ) : Mat α →ₐ[ℂ] Mat (β × Cfg d n) :=
  (sweepHom (spectatorGate f hf G) n).comp f

omit [Nonempty α] [Nonempty β] [NeZero d] in
lemma after_adj (G : Gate α d) (n : ℕ) (A : Mat α) :
    (after f hf G n A)ᴴ = after f hf G n Aᴴ := by
  rw [after,AlgHom.comp_apply,AlgHom.comp_apply,sweepHom_adj,hf]

def discrepancy (G : Gate α d) (X : Colours α d) (n : ℕ) :=
  separation (placed (after f hf G n) X) (placed (after g hg G n) X)

omit [Nonempty α] [Nonempty β] in
theorem Carries.after_step (h : Carries G X z) (n : ℕ) (i j : Fin d) :
    after f hf G (n+1) (X i j) = attach β d n
      (update (spectatorGate (after f hf G n) (after_adj f hf G n) G)
        (placed (after f hf G n) X) i j) :=
  (h.place f hf).step n i j

omit [Nonempty α] in
theorem Carries.recurrence (h : Carries G X z) (n : ℕ) :
    discrepancy f g hf hg G X (n+1) +
      ‖z‖^4/(2*d)*discrepancy f g hf hg G X n^2 ≤ discrepancy f g hf hg G X n := by
  have hr := (h.matched (after f hf G n) (after g hg G n)
    (after_adj f hf G n) (after_adj g hg G n)).decrease
  refine le_trans (le_of_eq ?_) hr
  simp only [discrepancy,separation,placed,h.after_step,← map_sub,ms_attach]

omit [Nonempty α] in
/-- In particular, one may put the two incoming copies on separate
registers, and then compare them after any common length of input. -/
theorem Carries.forget (h : Carries G X z) (n : ℕ) :
    (n:ℝ)*‖z‖^4*discrepancy f g hf hg G X n ≤ 2*d := by
  have hb := inverse_length (D:=discrepancy f g hf hg G X) (by positivity : 0 ≤ ‖z‖^4/(2*d))
    (fun i => separation_nonneg (placed (after f hf G i) X) (placed (after g hg G i) X)) (h.recurrence f g hf hg) n
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by
    have : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
    positivity),one_mul] at hb
  exact hb

end Kpz.Fluctuation
