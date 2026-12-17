import Kpz.Yangian.WeightSelection
import Kpz.Yangian.Cominuscule
import Kpz.Yangian.SymplecticSquare

/-!
# Root selection in the two grid families

For a rectangle only the upper bound on squared root lengths is
needed. For a symplectic fundamental the two-column coordinates
use a common positive scale. Every positive root has the form
eᵢ ± eⱼ, including 2eᵢ, and therefore has length at most two
in the unscaled ℓ¹ coordinates.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian

variable {N d n r s p : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
  {κ : Type*} [Fintype κ] [DecidableEq κ] {B : Rep G κ}
  {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
  {S : PairSpectrum V B J} {T : TensorSquare V J}

/-- A choice of root coordinates and highest weights of the
irreducible summands. The predicate on roots is independent of
the spin edges. -/
def PairSpectrum.Based (S : PairSpectrum V B J)
    (wt : J → L → ℝ) (allowed : (L → ℝ) → Prop) : Prop :=
  ∃ m, ∃ R : RootBasis V L (Fin m), ∃ H E u,
    S.HighestSectors R H E wt ∧ (∀ i, 0 < R.values u i) ∧
      ∀ i, allowed (R.rootWeight i)

theorem PairSpectrum.Based.selection {wt : J → L → ℝ} {allowed : (L → ℝ) → Prop}
    (D : S.Based wt allowed) (hV : V.cT ≠ 0)
    {j k : J} (e : S.graph.Adj j k) :
    wt j - wt k = 0 ∨ allowed (wt j - wt k) ∨ allowed (-(wt j - wt k)) := by
  obtain ⟨_,R,_,_,_,hs,hu,hr⟩ := D
  rcases hs.selection hV hu e with h | ⟨i,h⟩ | ⟨i,h⟩
  · exact Or.inl h
  · rw [h]
    exact Or.inr (Or.inl (hr i))
  rw [h, neg_neg]
  exact Or.inr (Or.inr (hr i))

def RectangleWeights.ofHighest (D : RectangleWeights S s p I L) (hV : V.cT ≠ 0)
    (hs : S.Based D.highest (fun w => w ⬝ᵥ w ≤ 2)) : Cominuscule S s p I L where
  toRectangleWeights := D
  selection := by
    obtain ⟨_,R,_,_,_,h,hu,hr⟩ := hs
    exact fun _ _ e => h.length_bound hV hu hr e

namespace Columns

def weight (n : ℕ) (δ : ℝ) (u v : ℕ) : Fin n → ℝ :=
  fun t => δ * row u v t

def symplecticRoot (δ : ℝ) (x : Fin n → ℝ) : Prop :=
  ∃ i j : Fin n, x = Pi.single i δ + Pi.single j δ ∨
    x = Pi.single i δ - Pi.single j δ

lemma root_bound {δ : ℝ} (hd : 0 < δ) {x : Fin n → ℝ} (hx : symplecticRoot δ x) :
    ∑ t, |x t| ≤ 2 * δ := by
  have hs (i : Fin n) : ∑ t, |Pi.single i δ t| = δ := by
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, abs_of_pos hd]
    · exact fun j _ hj => by rw [Pi.single_eq_of_ne hj, abs_zero]
    · simp
  obtain ⟨i,j,h⟩ := hx
  rw [show 2 * δ = (∑ t, |Pi.single i δ t|) + ∑ t, |Pi.single j δ t| by
    rw [hs, hs, two_mul], ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  rcases h with rfl | rfl
  · rw [Pi.add_apply]
    exact abs_add_le _ _
  rw [Pi.sub_apply, sub_eq_add_neg]
  simpa only [abs_neg] using abs_add_le ((Pi.single i δ : Fin n → ℝ) t)
    (-((Pi.single j δ : Fin n → ℝ) t))

lemma distance_real (a b : ℕ) : (distance a b : ℝ) = |(a : ℝ) - b| := by
  unfold distance
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h)), neg_sub]
  rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
    abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

lemma sum_weight {δ : ℝ} (hd : 0 < δ) (u v x y : ℕ) :
    ∑ t, |(weight n δ u v - weight n δ x y) t| =
      δ * (↑(∑ t ∈ Finset.range n, distance (row u v t) (row x y t)) : ℝ) := by
  rw [← Fin.sum_univ_eq_sum_range, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [distance_real, Pi.sub_apply, weight, weight, ← mul_sub, abs_mul, abs_of_pos hd]

end Columns

def SymplecticWeights.ofHighest (D : SymplecticWeights T n r) (hV : V.cT ≠ 0)
    {δ : ℝ} (hd : 0 < δ) (hs : T.pair.Based
      (fun j => Columns.weight n δ (D.u j) (D.v j)) (Columns.symplecticRoot δ)) :
    SymplecticSquare T n r where
  toSymplecticWeights := D
  selection := by
    intro j k e
    have he : T.pair.graph.Adj j k := by rwa [T.pair_graph]
    have hl : ∑ t, |(Columns.weight n δ (D.u j) (D.v j) -
        Columns.weight n δ (D.u k) (D.v k)) t| ≤ 2 * δ := by
      rcases hs.selection hV he with h | h | h
      · rw [h]
        simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero]
        positivity
      · exact Columns.root_bound hd h
      simpa only [Pi.neg_apply, abs_neg] using Columns.root_bound hd h
    rw [Columns.sum_weight hd, mul_comm 2, mul_le_mul_iff_right₀ hd] at hl
    exact_mod_cast hl

end Kpz.Yangian
