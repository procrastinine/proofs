import Kpz.Yangian.Coordinates

/-!
# Integer coordinates along orthogonal long roots

For two distinct vertices whose highest weights differ by a root,
the squared distance in the weight space is at most two. When the
vertices are indexed by integer coordinates along mutually orthogonal
roots of squared length two, just one coordinate changes, by one.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian

variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]

private lemma sq_diff_ge_one {a b : ℕ} (hn : a ≠ b) : 1 ≤ ((a : ℝ) - b)^2 := by
  rcases lt_or_gt_of_ne hn with h | h
  · have he : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
    nlinarith [sq_nonneg ((a : ℝ) - b + 1)]
  have he : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
  nlinarith [sq_nonneg ((a : ℝ) - b - 1)]

lemma step_of_dist {x y : I → ℕ} (hne : x ≠ y)
    (h : ∑ i, ((x i : ℝ) - y i)^2 ≤ 1) :
    ∃ i, UnitStep x y i ∨ UnitStep y x i := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have he := sq_diff_ge_one hi
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
  have hz := Finset.sum_nonneg (s := Finset.univ.erase i)
    (fun j _ => sq_nonneg ((x j : ℝ) - y j))
  have hf (j : I) (hj : j ≠ i) : x j = y j := by
    by_contra h'
    have hs := Finset.single_le_sum (s := Finset.univ.erase i)
      (fun j _ => sq_nonneg ((x j : ℝ) - y j)) (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
    linarith [sq_diff_ge_one h']
  refine ⟨i,?_⟩
  rcases lt_or_gt_of_ne hi with h' | h'
  · refine .inr ⟨?_,fun j hj => (hf j hj).symm⟩
    by_contra h''
    have hh : (x i : ℝ) + 2 ≤ y i := by exact_mod_cast (show x i + 2 ≤ y i by omega)
    nlinarith [sq_nonneg ((x i : ℝ) - y i + 2)]
  refine .inl ⟨?_,hf⟩
  by_contra h''
  have hh : (y i : ℝ) + 2 ≤ x i := by exact_mod_cast (show y i + 2 ≤ x i by omega)
  nlinarith [sq_nonneg ((x i : ℝ) - y i - 2)]

/-- Mutually orthogonal long roots in Euclidean coordinates. -/
structure LongRoots (I L : Type*) [Fintype L] where
  γ : I → L → ℝ
  norm : ∀ i, γ i ⬝ᵥ γ i = 2
  orth : ∀ i j, i ≠ j → γ i ⬝ᵥ γ j = 0

namespace LongRoots

variable (B : LongRoots I L)

def lower (x : I → ℝ) : L → ℝ := ∑ i, x i • B.γ i

lemma lower_pair (x : I → ℝ) (i : I) : B.γ i ⬝ᵥ B.lower x = x i * 2 := by
  rw [lower,dotProduct_sum,Finset.sum_eq_single i,dotProduct_smul,B.norm,smul_eq_mul]
  · intro j _ hj
    rw [dotProduct_smul,B.orth i j (Ne.symm hj),smul_zero]
  · simp

lemma lower_norm (x : I → ℝ) :
    B.lower x ⬝ᵥ B.lower x = 2 * ∑ i, (x i)^2 := by
  conv_lhs => lhs; rw [lower]
  rw [sum_dotProduct,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_dotProduct,B.lower_pair,smul_eq_mul]
  ring

lemma lower_sub (x y : I → ℝ) : B.lower x - B.lower y = B.lower (x-y) := by
  simp only [lower,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]

theorem step {x y : I → ℕ} {w z t : L → ℝ} (hw : w = t - B.lower (fun i => x i))
    (hz : z = t - B.lower (fun i => y i)) (hn : w ≠ z)
    (hd : (w-z) ⬝ᵥ (w-z) ≤ 2) : ∃ i, UnitStep x y i ∨ UnitStep y x i := by
  apply step_of_dist
  · intro he
    rw [hw,hz,he] at hn
    exact hn rfl
  rw [hw,hz,sub_sub_sub_cancel_left,B.lower_sub,B.lower_norm] at hd
  simp only [Pi.sub_apply] at hd
  have he (i : I) : ((y i : ℝ) - x i)^2 = ((x i : ℝ) - y i)^2 := by ring
  simp only [he] at hd
  linarith

end LongRoots

end Kpz.Yangian
