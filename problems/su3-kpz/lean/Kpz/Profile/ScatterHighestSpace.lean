import Kpz.Profile.ScatterEigenvectors

/-!
# A highest vector in every stable subspace

Give a vector the degree measured by the weighted sum of the diagonal
generators. Every raising operator strictly decreases the real part
of that degree on eigenvectors. The vectors killed by all raising
operators therefore form a nonzero space, stable under the commuting
diagonal operators.
-/

noncomputable section

open Matrix Finset Kpz.Lax
open scoped ComplexOrder

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {X : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)}
  {W : Submodule ℂ (ι → ℂ)}

def degreeOp (X : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)) :=
  ∑ i, (i.val : ℂ) • X i i

def highestSpace (X : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ))
    (W : Submodule ℂ (ι → ℂ)) : Submodule ℂ (ι → ℂ) where
  carrier := {v | v ∈ W ∧ ∀ i j, j < i → X i j *ᵥ v = 0}
  zero_mem' := ⟨W.zero_mem, fun _ _ _ => mulVec_zero _⟩
  add_mem' := by
    intro v u hv hu
    exact ⟨W.add_mem hv.1 hu.1, fun i j h => by rw [mulVec_add, hv.2 i j h, hu.2 i j h, add_zero]⟩
  smul_mem' := by
    intro c v hv
    exact ⟨W.smul_mem c hv.1, fun i j h => by rw [mulVec_smul, hv.2 i j h, smul_zero]⟩

lemma degree_shift (hx : Brackets X X) (i j : Fin d) :
    degreeOp X * X i j - X i j * degreeOp X =
      ((j.val : ℂ) - i.val) • X i j := by
  unfold Brackets at hx
  simp only [degreeOp, sum_mul, mul_sum, Matrix.smul_mul, Matrix.mul_smul, ← sum_sub_distrib,
    ← smul_sub, hx]
  simp [smul_sub, smul_ite, sum_sub_distrib, sub_smul]

lemma highestSpace_ne (hx : Brackets X X) (hs : Stable W X) (hw : W ≠ ⊥) :
    highestSpace X W ≠ ⊥ := by
  have hd (v : ι → ℂ) (hv : v ∈ W) : degreeOp X *ᵥ v ∈ W := by
    rw [degreeOp, sum_mulVec]
    refine W.sum_mem fun i _ => ?_
    rw [smul_mulVec]
    exact W.smul_mem _ (hs i i _ hv)
  obtain ⟨z, ⟨v,hv,hv₀,he⟩, hm⟩ := least_eigenvalue hw hd
  refine (Submodule.ne_bot_iff _).mpr ⟨v, ⟨hv, fun i j hij => ?_⟩, hv₀⟩
  by_contra h
  have h₁ : degreeOp X *ᵥ (X i j *ᵥ v) =
      ((j.val : ℂ) - i.val + z) • (X i j *ᵥ v) := by
    rw [mulVec_mulVec, sub_eq_iff_eq_add.mp (degree_shift hx i j), add_mulVec,
      smul_mulVec, ← mulVec_mulVec, he, mulVec_smul, add_smul]
  have h₂ := hm _ ⟨_, hs i j v hv, h, h₁⟩
  simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re] at h₂
  linarith [show (j.val : ℝ) < i.val by exact_mod_cast hij]

lemma highestSpace_stable (hx : Brackets X X) (hs : Stable W X)
    (k : Fin d) (v) (hv : v ∈ highestSpace X W) :
    X k k *ᵥ v ∈ highestSpace X W := by
  refine ⟨hs k k _ hv.1, fun i j h => ?_⟩
  have he := hx i j k k
  rw [mulVec_mulVec, sub_eq_iff_eq_add.mp he, add_mulVec, ← mulVec_mulVec,
    hv.2 i j h, mulVec_zero, add_zero, sub_mulVec]
  have h₁ : (if i = k then X k j else 0) *ᵥ v = 0 := by
    split_ifs with g
    · subst k
      exact hv.2 i j h
    exact zero_mulVec _
  have h₂ : (if k = j then X i k else 0) *ᵥ v = 0 := by
    split_ifs with g
    · subst k
      exact hv.2 i j h
    exact zero_mulVec _
  rw [h₁,h₂,sub_zero]

lemma diagonal_commute (hx : Brackets X X) (i j : Fin d) :
    Commute (X i i) (X j j) := by
  rcases eq_or_ne i j with h | h
  · subst j
    exact Commute.refl _
  have he := hx i i j j
  rw [ite_eq_right h, ite_eq_right h.symm, sub_zero] at he
  exact sub_eq_zero.mp he

theorem highest_exists (hx : Brackets X X) (hs : Stable W X) (hw : W ≠ ⊥) :
    ∃ v ∈ W, v ≠ 0 ∧ ∃ b : Fin d → ℂ, Extremal X v b := by
  obtain ⟨v,hv,hv₀,h⟩ := common_eigenvector (fun i => X i i) (diagonal_commute hx)
    (highestSpace_ne hx hs hw) (highestSpace_stable hx hs)
  choose b hb using h
  exact ⟨v,hv.1,hv₀,b,hb,hv.2⟩

lemma Extremal.dominant {v : ι → ℂ} {b : Fin d → ℂ} (h : Extremal X v b)
    (hx : Brackets X X) (hh : Xᴴ = X) (hv : v ≠ 0) {i j : Fin d} (hij : i < j) :
    (b j).re ≤ (b i).re := by
  have hs : (X i j)ᴴ = X j i := congrArg (fun M => M j i) hh
  have h₀ := dotProduct_star_self_nonneg (X i j *ᵥ v)
  have he := hx j i i j
  rw [ite_eq_left rfl, ite_eq_left rfl] at he
  rw [dot_mulVec_conj, hs, mulVec_mulVec, sub_eq_iff_eq_add.mp he, add_mulVec,
    ← mulVec_mulVec, h.kill j i hij, mulVec_zero, add_zero, sub_mulVec,
    h.diag, h.diag, ← sub_smul, dotProduct_smul, smul_eq_mul] at h₀
  have h₁ := (Complex.nonneg_iff.mp h₀).1
  obtain ⟨hp,hz⟩ := Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hv)
  rw [Complex.mul_re, ← hz, mul_zero, sub_zero, Complex.sub_re] at h₁
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h₁ hp)

end Kpz.Profile.Scatter
