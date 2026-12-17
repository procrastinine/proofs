import Kpz.Yangian.Support

/-!
# Exact volume dependence of a sum of translates

A traceless two-site operator has a part supported on both sites,
a left and a right marginal. In the sum of translates the two
marginals add in the interior and each occurs once at an endpoint.
The squared norm is therefore affine in the volume.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.Setting Kpz.Rows Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian

variable {d n : ℕ} [NeZero d]

def middles (n : ℕ) (i : Fin n) : Fin (n+2) := i.succ.castSucc

lemma middles_ne_zero (i : Fin n) : 0 ≠ middles n i := by
  intro he
  have h := congrArg Fin.val he
  simp [middles] at h

lemma middles_ne_last (i : Fin n) : Fin.last (n+1) ≠ middles n i := by
  intro he
  have h := congrArg Fin.val he
  simp [middles] at h
  omega

lemma ends_ne (n : ℕ) : 0 ≠ Fin.last (n+1) := by
  intro he
  have h := congrArg Fin.val he
  simp at h

def edgeTerms (A B : One d) (n : ℕ) : ChainOp d (n+2) :=
  loc 0 A + loc (Fin.last (n+1)) B + ∑ i, loc (middles n i) (A+B)

lemma sum_marginals (A B : One d) (n : ℕ) :
    translateSum (A ⊗ₖ 1 + 1 ⊗ₖ B) (n+1) = edgeTerms A B n := by
  unfold translateSum edgeTerms
  simp only [map_add, place_left, place_right, loc_add, Finset.sum_add_distrib]
  rw [Fin.sum_univ_succ (fun i : Fin (n+1) => loc i.castSucc A),
    Fin.sum_univ_castSucc (fun i : Fin (n+1) => loc i.succ B)]
  have hz : (0 : Fin (n+1)).castSucc = 0 := rfl
  have he : (Fin.last n).succ = Fin.last (n+1) := rfl
  have hm (i : Fin n) : i.castSucc.succ = middles n i := rfl
  simp only [hz, he, hm, middles]
  abel

lemma ms_edges {A B : One d} (ha : ntr A = 0) (hb : ntr B = 0) (n : ℕ) :
    ms (edgeTerms A B n) = ms A + ms B + n * ms (A+B) := by
  have hi : Function.Injective (middles n) := by
    intro i j h
    simpa [middles] using h
  have hab : ntr (A+B) = 0 := by rw [ntr_add, ha, hb, add_zero]
  rw [edgeTerms, ms_add_orth, ms_add_orth (loc_orth (ends_ne n) ha B),
    ms_loc, ms_loc, ms_sites hab _ hi]
  rw [conjTranspose_add, add_mul, ntr_add, Finset.mul_sum, Finset.mul_sum, ntr_sum, ntr_sum]
  simp only [fun i => loc_orth (middles_ne_zero i) ha (A+B),
    fun i => loc_orth (middles_ne_last i) hb (A+B), Finset.sum_const_zero, add_zero]

theorem ms_translate_exact {X : Two d} (hx : ntr X = 0) (n : ℕ) :
    ms (translateSum X (n+1)) =
      ((n : ℝ)+1) * ms (core X) + n * ms (trR X + trL X) + ms (trR X) + ms (trL X) := by
  have he : translateSum X (n+1) =
      translateSum (core X) (n+1) + edgeTerms (trR X) (trL X) n := by
    rw [← sum_marginals, translateSum, translateSum, translateSum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_add, core, sub_add_cancel]
  have hl := core_left hx
  have hr := core_right hx
  rw [he, ms_add_orth, ms_translateSum hl hr, ms_edges
    ((Kpz.LaxChain.ntr_trR X).trans hx) ((ntr_trL X).trans hx)]
  · push_cast
    ring
  · rw [edgeTerms, mul_add, mul_add, ntr_add, ntr_add,
      translate_orth_loc hl hr, translate_orth_loc hl hr, Finset.mul_sum, ntr_sum]
    simp only [translate_orth_loc hl hr, Finset.sum_const_zero, add_zero]

omit [NeZero d] in
lemma core_eq_marginal (X : Two d) :
    X - contrast (trR X) = core X + ((1 : One d) ⊗ₖ (trR X + trL X)) := by
  rw [contrast_apply, core, kronecker_add]
  abel

theorem ms_marginal {X : Two d} (hx : ntr X = 0) :
    ms (X - contrast (trR X)) = ms (core X) + ms (trR X + trL X) := by
  rw [core_eq_marginal, ms_add_orth]
  · apply congrArg (ms (core X) + ·)
    rw [ms, conjTranspose_kronecker, conjTranspose_one, ntr_pair, one_mul, ntr_one, one_mul]
    rfl
  · have he := place_orth_loc (core_left hx) (core_right hx) (0 : Fin 1) 1 (trR X + trL X)
    rw [← ntr_place (0 : Fin 1), place_mul, ← place_star, place_right]
    exact he

theorem ms_translate_affine {X : Two d} (hx : ntr X = 0) (n : ℕ) :
    ms (translateSum X (n+1)) = n * ms (X - contrast (trR X)) + ms X := by
  have he := ms_translate_exact hx 0
  have hs : ms (translateSum X 1) = ms X := by
    simp [translateSum, ms_place]
  rw [ms_translate_exact hx, ms_marginal hx]
  rw [Nat.cast_zero, hs] at he
  linarith

end Kpz.Yangian
