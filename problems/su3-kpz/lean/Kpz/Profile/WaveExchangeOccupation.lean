import Kpz.Profile.WaveExchangeColumn

/-!
# Solution of the compression equation for one column
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Filter Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator Topology Kronecker ComplexConjugate

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {d a s t : ℕ}


namespace Exterior
variable {n : ℕ} (w : Fin n ≃ WIdx d a) (ha : a ≤ d)

/-- In a sector with `k` occupied outside colours, the eigenvalue is
the reciprocal of the dimension of the degree-`k` symmetric power in
`t+1` variables. -/
def coeff (t k : ℕ) : ℂ := ((t+k).choose k : ℂ)⁻¹

lemma coeff_succ (t k : ℕ) :
    (t:ℂ) * coeff t (k+1) = (k+1:ℂ) * (coeff t k - coeff t (k+1)) := by
  have h : ((t:ℂ)+k+1)*((t+k).choose k : ℂ) = ((t+(k+1)).choose (k+1) : ℂ)*(k+1) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq (t+k) k).trans (by rw [add_assoc])
  have h₁ : ((t+k).choose k : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : k ≤ t+k)).ne'
  have h₂ : ((t+(k+1)).choose (k+1) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k+1 ≤ t+(k+1))).ne'
  unfold coeff
  field_simp
  linear_combination h

def diag (t : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun x => coeff t (count w ha x)

lemma block_comm (i j : Fin d) (h : i.val < a ↔ j.val < a) (t : ℕ) :
    wedgeE w j i * diag w ha t = diag w ha t * wedgeE w j i := by
  ext x y
  rw [diag,mul_diagonal,diagonal_mul]
  by_cases h₀ : wedgeE w j i x y = 0
  · simp [h₀]
  have ht := move w ha h₀
  have he : count w ha x = count w ha y := by
    split_ifs at ht <;> omega
  rw [he,mul_comm]

lemma occupation :
    (∑ k : Fin d with a ≤ k.val, wedgeE w k k) =
    Matrix.diagonal (fun x => (count w ha x : ℂ)) := by
  ext x y
  simp only [Matrix.sum_apply,wedgeE_diag_apply, diagonal_apply]
  by_cases h : x = y
  · subst y
    have he : (univ.filter fun k : Fin d => a ≤ k.val ∧ k ∈ (w x).val) =
        (w x).val \ (firstSubset ha).val := by
      ext k
      simp [firstSubset_mem,and_comm]
    simp only [ite_true, true_and,← sum_filter,filter_filter,he,sum_const,nsmul_eq_mul,mul_one,count]
  simp [h]

lemma correction_term (p : Transfer d a) (t : ℕ) :
    ∑ k, (wedgeE w k p.src * diag w ha t - diag w ha t * wedgeE w k p.src) * wedgeE w p.dst k =
    -((wedgeE w p.dst p.src * diag w ha t - diag w ha t * wedgeE w p.dst p.src) *
        Matrix.diagonal fun x => (count w ha x:ℂ)) := by
  let i := p.src
  let j := p.dst
  have hi : i.val < a := p.inside
  have hj : a ≤ j.val := p.outside
  have hij : i ≠ j := fun h => hi.not_ge (h.symm ▸ hj)
  rw [← occupation, Matrix.mul_sum, ← Finset.sum_neg_distrib,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : a ≤ k.val
  · have hik : i ≠ k := fun h => hi.not_ge (h.symm ▸ hk)
    have hh := wedgeE_anti w k i j k
    rw [ite_eq_right hij,ite_eq_right hik,add_zero] at hh
    rw [ite_eq_left hk,Matrix.sub_mul,Matrix.mul_assoc,← block_comm w ha k p.dst (by
      change k.val < a ↔ j.val < a; omega),← Matrix.mul_assoc,Matrix.mul_assoc (diag w ha t),
      eq_neg_of_add_eq_zero_left hh]
    rw [Matrix.sub_mul,Matrix.mul_assoc,← block_comm w ha k k Iff.rfl,← Matrix.mul_assoc,
      Matrix.mul_assoc (diag w ha t),Matrix.neg_mul, Matrix.mul_neg]
    abel
  · rw [ite_eq_right hk,block_comm w ha p.src k (by change i.val < a ↔ k.val < a; omega),
      sub_self,Matrix.zero_mul]

theorem equation (t : ℕ) : (column w ha).TopEquation (t:ℂ) (diag w ha t) := by
  constructor
  · change diag w ha t *ᵥ wedgeVector w ha = wedgeVector w ha
    funext x
    rw [diag,mulVec_diagonal,wedgeVector]
    by_cases he : x = w.symm (firstSubset ha)
    · simp [he,count_top,coeff]
    simp [he]
  intro p
  change (t:ℂ) • (diag w ha t * wedgeE w p.dst p.src) = ((1:ℕ):ℂ) •
    (wedgeE w p.dst p.src * diag w ha t - diag w ha t * wedgeE w p.dst p.src) -
    ∑ k, (wedgeE w k p.src * diag w ha t - diag w ha t * wedgeE w k p.src) * wedgeE w p.dst k
  rw [correction_term,Nat.cast_one,one_smul,sub_neg_eq_add]
  ext x y
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.sub_apply,
    diag,mul_diagonal,diagonal_mul]
  by_cases h : wedgeE w p.dst p.src x y = 0
  · simp [h]
  have he := move w ha h
  rw [ite_eq_right (not_le.mpr p.inside),ite_eq_left p.outside,add_zero] at he
  rw [he]
  linear_combination wedgeE w p.dst p.src x y * coeff_succ t (count w ha y)

end Exterior


end Kpz.Profile.Scatter
