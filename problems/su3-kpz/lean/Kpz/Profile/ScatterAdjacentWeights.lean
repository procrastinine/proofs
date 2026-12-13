import Kpz.Profile.ScatterAdjacentSpins
import Kpz.Profile.ScatterWeightMass
import Kpz.Profile.ScatterCentral

/-!
# Identifying the recovered rectangular pairs

Every nonzero subspace invariant under the recovered spins contains
a joint highest vector of horizontal or vertical type. The argument
uses the leading projection of a highest vector in the original
tensor square, followed by the total diagonal charge.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.CurrentBound

namespace Kpz.Profile.Scatter.RectangleModule

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d a s p q : ℕ} [NeZero d]
  (R : RectangleModule ι d a s) (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)
  {v : ι × ι → ℂ} {w : Fin d → ℂ}

include ha in
lemma occupied_lower (hw : Extremal R.pairZ v w) (hv : v ≠ 0)
    (i : Fin d) (hi : i.val < a) : (a:ℝ) ≤ (w i).re := by
  have he := hw.add_scalar ((s:ℂ) - a)
  rw [R.pairZ_eq, sub_add_cancel] at he
  have hh := ((R.leadingTest_spec he hv).range ha i).1
  rw [level, ite_eq_left hi, Complex.add_re, Complex.sub_re, Complex.natCast_re,
    Complex.natCast_re] at hh
  linarith

include ha in
lemma pairZ_diagonal :
    ∑ i, R.pairZ i i = (2 * (weightMass d (s+a) a : ℂ) - d * ((s:ℂ)+a)) • 1 := by
  simp only [R.pairZ_eq, pairAction, diagonalAction_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, sum_sub_distrib, sum_add_distrib]
  rw [← map_sum, ← map_sum, R.sum_diagonal ha.le, map_smul, map_smul, map_one, map_one,
    sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, weightMass]
  push_cast
  module

include ha in
lemma pairZ_mass (hv : v ≠ 0) (hw : Extremal R.pairZ v w) :
    (∑ i, w i) = 2 * (weightMass d (s+a) a : ℂ) - d * ((s:ℂ)+a) := by
  apply smul_left_injective ℂ hv
  dsimp only
  rw [sum_smul]
  simp_rw [← hw.diag]
  rw [← sum_mulVec, R.pairZ_diagonal ha, smul_mulVec, one_mulVec]

include ha₀ ha hs in
lemma allowed_heights (hv : v ≠ 0)
    (hp : p ≤ d) (hq : q ≤ d) (hp' : p ≤ (s+a)+1) (hq' : q ≤ (s+a)-1)
    (h₁ : Extremal R.plusSpin v (centeredWeight ((s+a)+1) p))
    (h₂ : Extremal R.minusSpin v (centeredWeight ((s+a)-1) q)) :
    p = a ∧ q = a ∨ p = a+1 ∧ q = a-1 := by
  have hw := h₁.add h₂
  rw [R.plus_minus_sum] at hw
  apply adjacent_heights (by omega) ha₀ ha hp hq hp' hq'
  · exact R.occupied_lower ha hw hv
  have he := R.pairZ_mass ha hv hw
  simp only [Pi.add_apply, sum_add_distrib, centeredWeight_sum hp, centeredWeight_sum hq] at he
  have hn : 1 ≤ s + a := by omega
  rw [Nat.cast_sub hn] at he
  apply Complex.ofReal_injective
  push_cast at he ⊢
  linear_combination he

include ha₀ ha hs in
theorem adjacent_highest {W : Submodule ℂ (ι × ι → ℂ)} (hw : W ≠ ⊥)
    (h₁ : Stable W R.plusSpin) (h₂ : Stable W R.minusSpin) :
    ∃ v ∈ W, v ≠ 0 ∧
      ((Extremal R.plusSpin v (centeredWeight ((s+a)+1) a) ∧
        Extremal R.minusSpin v (centeredWeight ((s+a)-1) a)) ∨
       (Extremal R.plusSpin v (centeredWeight ((s+a)+1) (a+1)) ∧
        Extremal R.minusSpin v (centeredWeight ((s+a)-1) (a-1)))) := by
  obtain ⟨hx,hy,hi⟩ := R.adjacent_actions ha₀ ha
  obtain ⟨hx',hy'⟩ := R.plus_minus_adjoint ha₀ ha
  obtain ⟨hxp,hyp⟩ := R.plus_minus_square ha₀ ha
  have hn : 1 ≤ s + a := by omega
  have h₃ : ((halfWidth a s - 1/2:ℝ):ℂ) + 1 = ((((s+a)+1:ℕ):ℂ)/2) := by
    rw [halfWidth]; push_cast; ring
  have h₄ : ((halfWidth a s - 1/2:ℝ):ℂ) = ((((s+a)-1:ℕ):ℂ)/2) := by
    rw [halfWidth, Nat.cast_sub hn]; push_cast; ring
  rw [h₃] at hxp
  rw [h₄] at hyp
  obtain ⟨v,hv,hv₀,p,q,hp,hq,hp',hq',hp₁,hq₁⟩ :=
    simultaneous_rectangles hx hy hi hx' hy' hxp hyp hw h₁ h₂
  refine ⟨v,hv,hv₀,?_⟩
  rcases R.allowed_heights ha₀ ha hs hv₀ hp hq hp' hq' hp₁ hq₁ with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨hp₁,hq₁⟩
  exact Or.inr ⟨hp₁,hq₁⟩

end Kpz.Profile.Scatter.RectangleModule
