module

public import Mbl.Probability.JetHellmann

/-!
# Differentiated spectral projections

Normalized derivative data at distinct energies are orthogonal to
every order. Their rank-one projections sum to the identity to every
order as well, without fixing eigenvector phases.
-/

@[expose] public section
noncomputable section

open Finset Matrix

namespace Mbl.Probability.JetState

open Jet

variable {α I : Type*} [DecidableEq α] [Fintype I] {H : Finset α → Matrix I I ℂ}
    (p z : JetState H)

/-- Column y of the projection onto the differentiated state. -/
def column (y : I) := pair (fun T U => star (p.vec T y) • p.vec U)

lemma column_eigen (y : I) : action H (p.column y) = scale p.energy (p.column y) := by
  funext S
  have hl : action H (p.column y) S =
      pair (fun T U => star (p.vec T y) • action H p.vec U) S := by
    rw [show pair (fun T U => star (p.vec T y) • action H p.vec U) S =
        pair (fun T U => pair (fun V W => star (p.vec T y) • H V *ᵥ p.vec W) U) S by
      simp only [pair, action, Finset.smul_sum]]
    rw [swap S (fun T V W => star (p.vec T y) • H V *ᵥ p.vec W)]
    simp only [action, column, pair, Matrix.mulVec_sum, Matrix.mulVec_smul]
  rw [hl, p.eigen]
  have hs := swap S (fun T V W => star (p.vec T y) • ((p.energy V : ℂ) • p.vec W))
  simpa only [scale, column, pair, Finset.smul_sum, smul_comm (star _) (_ : ℂ)] using hs

lemma overlap_column (y : I) (S : Finset α) :
    overlap z.vec (p.column y) S =
      pair (fun T U => star (p.vec T y) * overlap z.vec p.vec U) S := by
  have hs := swap S (fun T V W => star (p.vec T y) * (star (z.vec V) ⬝ᵥ p.vec W))
  simpa only [overlap, column, pair, dotProduct_sum, dotProduct_smul, smul_eq_mul, mul_sum]
    using hs.symm

lemma orthogonal (hH : ∀ S, (H S).IsHermitian) (hne : p.energy ∅ ≠ z.energy ∅)
    (S : Finset α) : overlap p.vec z.vec S = 0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hh := p.energy_difference z hH S
    simp only [sub_self, transition_zero, pair, sum_const_zero] at hh
    rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))] at hh
    · rw [sdiff_empty] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left
        (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne))
    · intro T hT hn
      rw [ih _ (sdiff_ssubset (mem_powerset.mp hT) (nonempty_iff_ne_empty.mpr hn)), mul_zero]

variable [DecidableEq I] {v : I → JetState H}

lemma column_pair (hH : ∀ S, (H S).IsHermitian) (he : Function.Injective fun i => (v i).energy ∅)
    (a i y : I) (S : Finset α) :
    overlap (v a).vec ((v i).column y) S = if a = i then star ((v a).vec S y) else 0 := by
  rw [overlap_column]
  by_cases h : a = i
  · subst i
    simp only [JetState.unit, mul_ite, mul_one, mul_zero, pair_right_zero, ite_true]
  · simp only [orthogonal (v a) (v i) hH (he.ne h), mul_zero, pair, sum_const_zero, h, ite_false]

private lemma total_base (hH : ∀ S, (H S).IsHermitian)
    (he : Function.Injective fun i => (v i).energy ∅)
    {u : I → ℂ} (h : ∀ i, star ((v i).vec ∅) ⬝ᵥ u = 0) : u = 0 := by
  let U := Matrix.of fun i j => (v j).vec ∅ i
  have hu : Uᴴ * U = 1 := by
    ext i j
    rw [Matrix.one_apply]
    change star ((v i).vec ∅) ⬝ᵥ (v j).vec ∅ = _
    by_cases hij : i = j
    · subst j
      simpa only [overlap, pair_empty, ite_true] using (v i).unit ∅
    · simpa only [overlap, pair_empty, hij, ite_false] using
        (v i).orthogonal (v j) hH (he.ne hij) ∅
  have hh : Uᴴ *ᵥ u = 0 := funext h
  rw [← one_mulVec u, ← (mul_eq_one_comm.mp hu), ← mulVec_mulVec, hh, mulVec_zero]

private lemma total (hH : ∀ S, (H S).IsHermitian)
    (he : Function.Injective fun i => (v i).energy ∅)
    (u : Finset α → I → ℂ) (h : ∀ i S, overlap (v i).vec u S = 0) (S : Finset α) : u S = 0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    refine total_base hH he fun i => ?_
    have hh := h i S
    rw [overlap, pair, sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))] at hh
    · simpa only [sdiff_empty] using hh
    · intro T hT hn
      rw [ih _ (sdiff_ssubset (mem_powerset.mp hT) (nonempty_iff_ne_empty.mpr hn)), dotProduct_zero]

theorem column_complete (hH : ∀ S, (H S).IsHermitian)
    (he : Function.Injective fun i => (v i).energy ∅) (y : I) (S : Finset α) :
    ∑ i, (v i).column y S = if S = ∅ then Pi.single y 1 else 0 := by
  let u : Finset α → I → ℂ := fun T => ∑ i, (v i).column y T
  let w : Finset α → I → ℂ := fun T => if T = ∅ then Pi.single y 1 else 0
  have hu (a : I) (T : Finset α) : overlap (v a).vec u T = star ((v a).vec T y) := by
    have hh : overlap (v a).vec u T = ∑ i, overlap (v a).vec ((v i).column y) T := by
      simp only [overlap, pair, u, dotProduct_sum]
      exact sum_comm
    rw [hh]
    simp [column_pair hH he]
  have hw (a : I) (T : Finset α) : overlap (v a).vec w T = star ((v a).vec T y) := by
    simp only [overlap, w, apply_ite (dotProduct _), dotProduct_single, mul_one, dotProduct_zero,
      Pi.star_apply, pair_right_zero]
  have hz (a : I) (T : Finset α) : overlap (v a).vec (u - w) T = 0 := by
    have hh : overlap (v a).vec (u - w) T = overlap (v a).vec u T - overlap (v a).vec w T := by
      simp only [overlap, pair, Pi.sub_apply, dotProduct_sub, sum_sub_distrib]
    rw [hh, hu, hw, sub_self]
  exact sub_eq_zero.mp (total hH he _ hz S)

end Mbl.Probability.JetState
