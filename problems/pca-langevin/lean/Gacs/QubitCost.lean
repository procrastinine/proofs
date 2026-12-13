import Gacs.QubitLines
import Gacs.QubitBounds

/-!
# Estimate for each coefficient of the full array

A site with one insertion is charged for a single inverse power of
the angle. With two or more insertions use the general bound on the
same coordinate. This is enough for the deletion induction.
-/

open Finset
noncomputable section
namespace Gacs.Critical.Drive
open LocalWeights

variable {X : Type*} [Fintype X] [DecidableEq X] {P : Footprints ℕ X}
    {a : ℕ → ℝ} {D : Drive P} {h : ℝ} {n : ℕ}

structure Small (D : Drive P) (a : ℕ → ℝ) (n : ℕ) (h : ℝ) : Prop where
  pos : 0 < h
  small : h^2 ≤ 3/4
  time : ∀ x, D.gain n x = (1-h^2)/3
  cost : ∀ i, |a i| * (40/h) ^ (P.F i).card ≤ P.b i

namespace Small

variable (S : D.Small a n h)

include S in
theorem ref (x : X) (l : Label) :
    coord h ((D.circuit a).line x ∅ n) l = 1 := by
  rw [D.ideal,S.time]
  exact reference S.pos.ne' l

include S in
theorem cost_one (x : X) (l : Label) (A : Finset ℕ) :
    |coord h ((D.circuit a).line x A n) l| ≤ ∏ i ∈ A, if x ∈ P.F i then 40/h else 1 := by
  have hs : h ≤ 1 := by nlinarith [S.small]
  have hm : 1 ≤ 40/h := (le_div_iff₀ S.pos).mpr (by linarith)
  have hb (b : Pair) : |(D.circuit a).line x A n b| ≤ 1 :=
    (norm_le_pi_norm ((D.circuit a).line x A n) b).trans ((D.circuit a).line_bound x A n)
  let B := A.filter (fun i => x ∈ P.F i)
  have he : (D.circuit a).line x A n = (D.circuit a).line x B n := by
    have hj : ∀ i ∈ A \ B, x ∉ P.F i := by
      intro i hi hx
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hx⟩)
    have he' := (D.circuit a).line_ignore x B (A \ B) n hj
    rwa [union_sdiff_of_subset (filter_subset _ _)] at he'
  rw [← prod_filter,prod_const]
  change _ ≤ (40/h)^B.card
  rcases B.eq_empty_or_nonempty with he'|hne
  · rw [he,he',S.ref,abs_one,card_empty,pow_zero]
  rcases (Nat.eq_or_lt_of_le (card_pos.mpr hne)) with hc|hc
  · obtain ⟨i,hi⟩ := card_eq_one.mp hc.symm
    have hx : x ∈ P.F i :=
      (mem_filter.mp (show i ∈ B by rw [hi]; exact mem_singleton_self _)).2
    rw [← hc,pow_one]
    by_cases hin : i < n
    · apply one_cost S.pos hs hb _ l
      rw [he,hi]
      simp [normal,mass,corr,D.singleton a x i n hin hx]
    · rw [he,hi,show ({i} : Finset ℕ) = insert i ∅ from rfl,
        (D.circuit a).late _ _ _ _ (le_of_not_gt hin),S.ref,abs_one]
      exact hm
  · exact (two_cost S.pos hs hb l).trans (pow_le_pow_right₀ hm hc)

def response (l : X → Label) : Response P a where
  q x A := coord h ((D.circuit a).line x A n) (l x)
  M := 40/h
  unit x := S.ref x _
  ignore x A B hB := by rw [(D.circuit a).line_ignore x A B n hB]
  one := (le_div_iff₀ S.pos).mpr (by nlinarith [S.small])
  cost_one x A := S.cost_one x _ A
  cost := S.cost

end Small
end Gacs.Critical.Drive
