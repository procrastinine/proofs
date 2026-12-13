module

public import Mbl.LateTime.OperatorAverage

/-!
# A finite-time commutator bound independent of the number of levels

For two Hermitian signs with no diagonal entries in an energy basis,
pair-sum separation controls the time average in operator norm.
The estimate therefore holds simultaneously for every input state.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Mbl.LateTime

open Memory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B U H : Matrix ι ι ℂ}
    {E : ι → ℝ} {δ T : ℝ}

lemma sign_contraction (hA : A.IsHermitian) (ha : A * A = 1) : ‖A‖ ≤ 1 := by
  cases isEmpty_or_nonempty ι with
  | inl h => rw [Subsingleton.elim A 0, norm_zero]; exact zero_le_one
  | inr h =>
    have hh : ‖star A * A‖ = ‖A‖ * ‖A‖ := CStarRing.norm_star_mul_self
    rw [hA.star_eq, ha, norm_one] at hh
    nlinarith

lemma otoc_continuous (hH : H.IsHermitian) (A B : Matrix ι ι ℂ) :
    Continuous (otoc H A B) := by
  have h := orbit_continuous hH A
  exact ((h.mul continuous_const).mul h).mul continuous_const

lemma commutatorSquare_continuous (hH : H.IsHermitian) (A B : Matrix ι ι ℂ) :
    Continuous (commutatorSquare H A B) := by
  have h := orbit_continuous hH A
  have hc : Continuous (fun t => orbit H A t * B - B * orbit H A t) :=
    (h.mul continuous_const).sub (continuous_const.mul h)
  exact hc.star.mul hc

lemma mean_commutatorSquare (hH : H.IsHermitian) (hA : A.IsHermitian) (ha : A * A = 1)
    (hB : B.IsHermitian) (hb : B * B = 1) (hT : 0 < T) :
    mean (commutatorSquare H A B) T = squareFromProduct (mean (otoc H A B) T) := by
  have ho := otoc_continuous hH A B
  have hs : Continuous (fun t => 1 + 1 - otoc H A B t) := continuous_const.sub ho
  rw [commutator_eq hH hA ha hB hb]
  simp only [squareFromProduct]
  rw [mean_sub hs (F := fun t => 1 + 1 - otoc H A B t)
    (G := fun t => star (otoc H A B t)) ho.star,
    mean_sub continuous_const ho, mean_const hT, mean_star ho]

theorem finite_otoc (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (hδ : 0 < δ) (hT : 0 < T) (hpair : PairGap E δ)
    (hA : A.IsHermitian) (ha : ‖A‖ ≤ 1) (hB : B.IsHermitian) (hb : ‖B‖ ≤ 1)
    (hx : ∀ i, coords U A i i = 0) (hy : ∀ i, coords U B i i = 0) :
    ‖mean (otoc H A B) T‖ ≤ 18 / (T*δ) := by
  have hh := operator_dephasing hU hE hδ hT hpair ha hb hB hx hy
  simp_rw [fun t => (orbit_hermitian H hA t).star_eq] at hh
  have ho := orbit_continuous (hermitian_of_levels hU hE) A
  have hc : Continuous (fun t => orbit H A t * B * orbit H A t) :=
    (ho.mul continuous_const).mul ho
  unfold otoc
  rw [mean_mul_right hc]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hb).trans hh)

theorem fronttime (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (hδ : 0 < δ) (hT : 0 < T) (hpair : PairGap E δ)
    (hA : A.IsHermitian) (ha : A * A = 1) (hB : B.IsHermitian) (hb : B * B = 1)
    (hx : ∀ i, coords U A i i = 0) (hy : ∀ i, coords U B i i = 0) :
    ‖mean (commutatorSquare H A B) T - (1 + 1)‖ ≤ 36 / (T*δ) := by
  have hh := finite_otoc hU hE hδ hT hpair hA (sign_contraction hA ha) hB
    (sign_contraction hB hb) hx hy
  rw [mean_commutatorSquare (hermitian_of_levels hU hE) hA ha hB hb hT]
  let X := mean (otoc H A B) T
  rw [show squareFromProduct X - (1 + 1) = -(X + star X) by
    unfold squareFromProduct; abel, norm_neg]
  apply (norm_add_le _ _).trans
  rw [norm_star]
  exact (add_le_add hh hh).trans_eq (by ring)

end Mbl.LateTime
