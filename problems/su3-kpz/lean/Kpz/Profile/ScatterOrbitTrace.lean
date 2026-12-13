import Kpz.Profile.ScatterOrbitProjection
import Kpz.Rows.Gate

/-!
# A two-summand formula for normalized traces

If every nonzero invariant subspace contains an isometric copy of
one of two model products, the same pair of coefficients describes
the normalized trace of every operator compatible with the inclusions.
This allows a single quadratic observable to identify both weights.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Rows.Gate

namespace Kpz.Profile.Scatter.Pencil

variable {ι κ μ d : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype μ] [DecidableEq μ] [Nonempty μ]
  [Fintype d] [LinearOrder d]
  {P : Pencil d (Matrix ι ι ℂ)} {Q : Pencil d (Matrix κ κ ℂ)} {R : Pencil d (Matrix μ μ ℂ)}

def Contains (R : Pencil d (Matrix μ μ ℂ)) (P : Pencil d (Matrix ι ι ℂ))
    (W : Submodule ℂ (μ → ℂ)) : Prop :=
  ∃ U, P.Embeds R U ∧ ∀ v, U *ᵥ v ∈ W

def Splits (R : Pencil d (Matrix μ μ ℂ)) (P : Pencil d (Matrix ι ι ℂ))
    (Q : Pencil d (Matrix κ κ ℂ)) : Prop :=
  ∀ W : Submodule ℂ (μ → ℂ), W ≠ ⊥ → Stable W R.S → Stable W R.C →
    R.Contains P W ∨ R.Contains Q W

lemma Splits.trace (h : R.Splits P Q) {T : Matrix μ μ ℂ} (ht : R.Reduces T) :
    ∃ a b : ℂ, ∀ A B C, P.Consistent R A C → Q.Consistent R B C →
      Matrix.trace (T * C) = a * Matrix.trace A + b * Matrix.trace B := by
  generalize hn : Module.finrank ℂ (fixed T) = n
  induction n using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    by_cases hw : fixed T = ⊥
    · refine ⟨0,0,fun A B C _ _ => ?_⟩
      simp [ht.zero_of_fixed hw]
    rcases h _ hw (stable_fixed ht.linear) (stable_fixed ht.constant) with
      ⟨U,hu,hf⟩ | ⟨U,hu,hf⟩
    · obtain ⟨a,b,hab⟩ := ih _ ((ht.dimension hu hf).trans_eq hn) (ht.remove hu hf) rfl
      refine ⟨a+1,b,fun A B C ha hb => ?_⟩
      have he := hab A B C ha hb
      rw [Matrix.sub_mul, Matrix.trace_sub, ha.trace_projection hu] at he
      linear_combination he
    obtain ⟨a,b,hab⟩ := ih _ ((ht.dimension hu hf).trans_eq hn) (ht.remove hu hf) rfl
    refine ⟨a,b+1,fun A B C ha hb => ?_⟩
    have he := hab A B C ha hb
    rw [Matrix.sub_mul, Matrix.trace_sub, hb.trace_projection hu] at he
    linear_combination he

lemma Consistent.one : P.Consistent R 1 1 := by
  intro U _
  rw [Matrix.mul_one, Matrix.one_mul]

theorem Splits.normalized (h : R.Splits P Q) :
    ∃ p : ℂ, ∀ A B C, P.Consistent R A C → Q.Consistent R B C →
      tauA C = (1-p) * tauA A + p * tauA B := by
  obtain ⟨a,b,hab⟩ := h.trace Reduces.one
  let α := (Fintype.card μ : ℂ)⁻¹ * a * Fintype.card ι
  let β := (Fintype.card μ : ℂ)⁻¹ * b * Fintype.card κ
  have he (A B C) (ha : P.Consistent R A C) (hb : Q.Consistent R B C) :
      tauA C = α * tauA A + β * tauA B := by
    have h₁ := hab A B C ha hb
    rw [Matrix.one_mul] at h₁
    have hi : (Fintype.card ι:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hk : (Fintype.card κ:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    unfold tauA α β
    rw [h₁]
    field_simp
  have h₀ := he _ _ _ Consistent.one Consistent.one
  rw [tauA_one, tauA_one, tauA_one, mul_one, mul_one] at h₀
  exact ⟨β, by rw [show 1 - β = α by linear_combination h₀]; exact he⟩

end Kpz.Profile.Scatter.Pencil
