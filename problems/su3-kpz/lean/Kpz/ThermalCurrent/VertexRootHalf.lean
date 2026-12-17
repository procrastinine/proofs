import Kpz.ThermalCurrent.VertexRootCover

/-!
# The half sum against a long root

If a positive root pairs negatively with a long root of grade one,
adding the long root gives a second positive root of grade one.
Integrality makes the second pairing at least as large as the
absolute value of the first. These pairs account for every negative
term in the sum over positive roots.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


namespace Branching

open Kpz.ThermalRegister.Casimir

variable {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J L : Type} [Fintype L] [Fintype J] {R : RootBasis V L J}
    {ρ ω η : L → ℝ} {Γ : LongRoots I L} {a : I → J}
    {X : Matrix (Fin d) Unit ℂ} {Y : Matrix Unit (Fin d) ℂ}


lemma square_positive (R : RootBasis V L J) (i : J) :
    0 < R.rootWeight i ⬝ᵥ R.rootWeight i := by
  obtain ⟨b,hb⟩ := R.nonzero i
  exact Finset.sum_pos' (fun a _ => mul_self_nonneg _) ⟨b,mem_univ _,mul_self_pos.mpr hb⟩

variable [Nonempty J] {i j : J}

lemma offset (h : RootFrame R ρ)
    (hc : ∀ j, ω ⬝ᵥ R.rootWeight j = 0 ∨ ω ⬝ᵥ R.rootWeight j = 1)
    (hi : ω ⬝ᵥ R.rootWeight i = 1) (hn : R.rootWeight i ⬝ᵥ R.rootWeight i = 2)
    (hj : R.rootWeight j ⬝ᵥ R.rootWeight i < 0) :
    ∃ k, R.rootWeight k = R.rootWeight j + R.rootWeight i ∧
      0 ≤ R.rootWeight j ⬝ᵥ R.rootWeight i + R.rootWeight k ⬝ᵥ R.rootWeight i := by
  obtain ⟨k,hk⟩ := RootBasis.add_of_negative h.positive (h.faithful j) (h.faithful i) hj
  have he := RootBasis.weight_add hk
  have hg : ω ⬝ᵥ R.rootWeight k = 1 := by
    have hx := hc k
    rw [he,dotProduct_add,hi] at hx ⊢
    rcases hc j with hh | hh <;> rcases hx with ha | ha <;> linarith
  have hp := square_positive R k
  obtain ⟨n,hv⟩ := grade_integral h hc i k hi hg hn
  rw [dotProduct_comm] at hv
  have hb : 1 ≤ (n:ℝ) := by
    have hq : 0 < (n:ℝ) := by
      rw [he,add_dotProduct,hn] at hv
      rw [he,add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm (R.rootWeight i)
        (R.rootWeight j)] at hp
      linarith [h.short j]
    exact_mod_cast (show 1 ≤ n from Nat.succ_le_of_lt (by exact_mod_cast hq))
  refine ⟨k,he,?_⟩
  rw [he,add_dotProduct,hn] at hv ⊢
  linarith

theorem half_nonneg (h : RootFrame R ρ)
    (hc : ∀ j, ω ⬝ᵥ R.rootWeight j = 0 ∨ ω ⬝ᵥ R.rootWeight j = 1)
    (hi : ω ⬝ᵥ R.rootWeight i = 1) (hn : R.rootWeight i ⬝ᵥ R.rootWeight i = 2) :
    0 ≤ ρ ⬝ᵥ R.rootWeight i := by
  classical
  let f := fun j => R.rootWeight j ⬝ᵥ R.rootWeight i
  let A := univ.filter (fun j => f j < 0)
  have hm (j : J) (h : j ∈ A) : f j < 0 := (mem_filter.mp h).2
  have hh (j : J) : ∃ k, j ∈ A → R.rootWeight k = R.rootWeight j + R.rootWeight i ∧
      0 ≤ f j + f k := by
    by_cases hj : j ∈ A
    · obtain ⟨k,hk⟩ := offset h hc hi hn (hm j hj)
      exact ⟨k,fun _ => hk⟩
    exact ⟨j,fun he => (hj he).elim⟩
  choose g hg using hh
  have hi' : Set.InjOn g (↑A) := by
    intro a ha b hb he
    apply h.distinct
    apply add_right_cancel (b:=R.rootWeight i)
    rw [← (hg a ha).1,← (hg b hb).1,he]
  have hd : Disjoint A (A.image g) := by
    refine Finset.disjoint_left.mpr (fun j hj he => ?_)
    obtain ⟨k,hk,rfl⟩ := mem_image.mp he
    linarith [(hg k hk).2,hm k hk,hm _ hj]
  have hv : 0 ≤ ∑ j ∈ A ∪ A.image g, f j := by
    rw [sum_union hd,sum_image hi',← sum_add_distrib]
    exact sum_nonneg fun j hj => (hg j hj).2
  have hw : 0 ≤ ∑ j, f j := hv.trans
    (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ hj => by
      by_contra! hz
      exact hj (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hz⟩)))
  change 0 ≤ ∑ j, R.rootWeight j ⬝ᵥ R.rootWeight i at hw
  rw [← sum_dotProduct,h.half,smul_dotProduct,smul_eq_mul] at hw
  linarith

end Branching
end Kpz.ThermalCurrent
