import Kpz.ThermalCurrent.VertexQuadraticGram

/-!
# Log concavity and monotonicity for infinite commuting towers
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped MatrixOrder ComplexOrder

namespace Kpz.ThermalCurrent.ShortRoot

variable {α β γ : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}
    {A : Rep G α} {B : Rep G β} {C : Rep G γ}


namespace Transition

/-- Adjacent normalized transitions with symmetric products force a
log-concavity inequality on the dimensions of the three spaces. -/
theorem log_concave [Nonempty α] [Nonempty β]
    (D : Transition A B) (E : Transition B C)
    (hc : ∀ a b, E.E a * D.E b = E.E b * D.E a) :
    Fintype.card α * Fintype.card γ ≤ Fintype.card β ^ 2 := by
  let q := (Fintype.card β:ℝ) / Fintype.card α
  let p := (Fintype.card γ:ℝ) / Fintype.card β
  have he : ∑ a, (D.E a)ᴴ * D.E a = (q:ℂ) • 1 := by
    simp only [q,Complex.ofReal_div,Complex.ofReal_natCast,D.right_norm]
  have hf : ∑ a, (E.E a)ᴴ * E.E a = (p:ℂ) • 1 := by
    simp only [p,Complex.ofReal_div,Complex.ofReal_natCast,E.right_norm]
  have hg := gram_difference D.E E.E D.norm E.norm he hf hc
  let i : β := Classical.choice ‹Nonempty β›
  have hp : 0 ≤ (((q-p:ℝ):ℂ) • (1 : Matrix β β ℂ)) i i := by
    rw [← hg,Matrix.sum_apply]
    refine sum_nonneg fun a _ => ?_
    rw [Matrix.sum_apply]
    exact sum_nonneg fun _ _ => (posSemidef_conjTranspose_mul_self _).diag_nonneg
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one] at hp
  have hp' : 0 ≤ q-p := (Complex.nonneg_iff.mp hp).1
  have hh := (div_le_div_iff₀ (by positivity : 0 < (Fintype.card β:ℝ))
    (by positivity : 0 < (Fintype.card α:ℝ))).mp (sub_nonneg.mp hp')
  rw [mul_comm,← sq] at hh
  exact_mod_cast hh

end Transition

namespace Tower

theorem log_concave (T : Tower V h) (j : ℕ) :
    (T.level j).n * (T.level (j+2)).n ≤ (T.level (j+1)).n ^ 2 := by
  simpa only [Fintype.card_fin] using
    (T.step j).log_concave (T.step (j+1)) (T.commute j)

/-- In an infinite tower a strict decrease could never stop. -/
theorem monotone (T : Tower V h) : Monotone (fun j => (T.level j).n) := by
  apply monotone_nat_of_le_succ
  intro j
  by_contra! he
  have hd (n : ℕ) : (T.level (j+n+1)).n < (T.level (j+n)).n := by
    induction n with
    | zero => exact he
    | succ n ih =>
      have hp : 0 < (T.level (j+n+1)).n := Nat.pos_of_ne_zero (NeZero.ne _)
      have hh := T.log_concave (j+n)
      rw [sq] at hh
      have hb := hh.trans_lt (Nat.mul_lt_mul_of_pos_right ih hp)
      exact Nat.lt_of_mul_lt_mul_left hb
  have hl : ∀ n, (T.level (j+n)).n + n ≤ (T.level j).n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := hd n
      change (T.level (j+n+1)).n + (n+1) ≤ (T.level j).n
      omega
  have hm := hl ((T.level j).n+1)
  omega

end Tower

end Kpz.ThermalCurrent.ShortRoot
