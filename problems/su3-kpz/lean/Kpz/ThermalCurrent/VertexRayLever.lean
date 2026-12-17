import Kpz.ThermalCurrent.VertexRayShortest
import Kpz.ThermalCurrent.VertexRayEdge

/-!
# The zero weight on the short-root site

A single raising operator suffices to test a zero-weight highest
vector for the Levi algebra. It suffices that every other shortest
positive root outside the Levi algebra decomposes as a sum of two
positive roots. Longer roots are already excluded
by the radius bound.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Kpz.ThermalVertex Kpz.ThermalRegister

variable {I I₀ L J : Type} [Fintype I] [Fintype I₀] [Fintype L] [Fintype J]
    {m s t : ℕ} {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ}
    {Γ : LongRoots I L} {Γ₀ : LongRoots I₀ L}
    {U : RootBasis V L J} {W : Rep G (Fin n)} {R : RootBasis W L J}

open Branching
open scoped ComplexOrder

namespace ShortRoot

variable {η ξ μ : L → ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ} {z w : Matrix Unit (Fin d) ℂ}


variable {E F : One d} {u : L → ℝ} {i j k p : J} {y : Matrix (Fin d) Unit ℂ}


/-- Every sum in the positive system has a nonzero bracket. Positive
pairing with a summand is handled by lowering from the sum. -/
lemma sum_nonzero (H : RootFrame U ρ) (he : U.rootWeight k = U.rootWeight i + U.rootWeight j) :
    U.N i j k ≠ 0 := by
  have : Nonempty J := ⟨i⟩
  by_cases hp : U.rootWeight i ⬝ᵥ U.rootWeight j < 0
  · exact RootBasis.add_at H.positive H.distinct (H.faithful i) (H.faithful j) hp he
  have hq : 0 < U.values (U.rootWeight i) k := by
    change 0 < U.rootWeight i ⬝ᵥ U.rootWeight k
    rw [he,dotProduct_add]
    exact add_pos_of_pos_of_nonneg (square_positive U i) (le_of_not_gt hp)
  obtain ⟨u,hu⟩ := H.chamber
  have ht : U.values u i < U.values u k := by
    change u ⬝ᵥ U.rootWeight i < u ⬝ᵥ U.rootWeight k
    rw [he,dotProduct_add]
    exact lt_add_of_pos_right _ (hu j)
  obtain ⟨p,hp⟩ := RootBasis.sub_of_positive H.positive (H.faithful i) (H.faithful k)
    hq (Branching.additive U u) (fun a => (hu a).le) ht
  have h := H.distinct (add_left_cancel ((RootBasis.weight_add hp).symm.trans he))
  exact h ▸ hp

/-- The simple root omitted from the Levi factor may be chosen by
this condition on positive roots. -/
def Generates (U : RootBasis V L J) (μ : L → ℝ) (p : J) : Prop :=
  ∀ k, μ ⬝ᵥ U.rootWeight k = 0 ∨ k = p ∨ μ ⬝ᵥ μ < U.rootWeight k ⬝ᵥ U.rootWeight k ∨
    ∃ i j, U.rootWeight k = U.rootWeight i + U.rootWeight j

lemma Shortest.ne_zero (hs : Shortest U μ) : μ ≠ 0 := by
  obtain ⟨i,hi⟩ := hs.root
  obtain ⟨a,ha⟩ := U.nonzero i
  exact fun h => ha (congrFun (hi.trans h) a)

lemma Shortest.lower (hs : Shortest U μ) (hw : U.rootOrZero η) (hn : η ≠ 0) :
    μ ⬝ᵥ μ ≤ η ⬝ᵥ η := by
  rcases hw with h|⟨j,h⟩|⟨j,h⟩
  · exact (hn h).elim
  · exact h.symm ▸ hs.least j
  rw [h,neg_dotProduct,dotProduct_neg,neg_neg]
  exact hs.least j

theorem no_zero [Nonempty J] (H : RootFrame U ρ) (hx : U.HighestColumn μ x)
    (hs : Shortest U μ) (hw : U.HasWeight X 0) (hn : X ≠ 0)
    (hg : ∀ k, U.E k * X = 0 ∨ μ ⬝ᵥ μ < U.rootWeight k ⬝ᵥ U.rootWeight k ∨
      ∃ i j, U.rootWeight k = U.rootWeight i + U.rootWeight j) : False := by
  obtain ⟨u,hu⟩ := H.chamber
  apply hs.ne_zero
  symm
  apply highest_eq H.positive.ne' hx hw hn
  by_contra! h
  obtain ⟨l,hl⟩ := h
  classical
  let S := univ.filter (fun i => U.E i * X ≠ 0)
  obtain ⟨k,hk,hm⟩ := exists_min_image S (U.values u)
    ⟨l,mem_filter.mpr ⟨mem_univ _,hl⟩⟩
  have hn' := (mem_filter.mp hk).2
  rcases hg k with h₁|h₁|⟨i,j,h₁⟩
  · exact hn' h₁
  · have hb := StringWeight.radius H hx (StringWeight.step (U.adjoint_raise k) hw) hn'
    rw [zero_add] at hb
    exact h₁.not_ge hb
  have hc := sum_nonzero H h₁
  have ht : U.values u k = U.values u i + U.values u j := by
    change u ⬝ᵥ U.rootWeight k = u ⬝ᵥ U.rootWeight i + u ⬝ᵥ U.rootWeight j
    rw [h₁,dotProduct_add]
  have hi : U.E i * X = 0 := by
    by_contra h
    linarith [hm i (mem_filter.mpr ⟨mem_univ _,h⟩),hu j]
  have hj : U.E j * X = 0 := by
    by_contra h
    linarith [hm j (mem_filter.mpr ⟨mem_univ _,h⟩),hu i]
  have hb := congrArg (· * X) (Reduction.root_commutator H hc)
  rw [ad_apply,sub_mul,mul_assoc,hj,mul_zero,mul_assoc,hi,mul_zero,sub_self,
    smul_mul_assoc] at hb
  exact hn' ((smul_eq_zero.mp hb.symm).resolve_left (Complex.ofReal_ne_zero.mpr hc))

theorem zero_injective (H : RootFrame U ρ) (hx : U.HighestColumn μ x)
    (hs : Shortest U μ) (hg : Generates U μ p)
    (hw : U.HasWeight X 0) (hn : X ≠ 0)
    (he : ∀ i, U.values μ i = 0 → U.E i * X = 0) : U.E p * X ≠ 0 := by
  have : Nonempty J := ⟨p⟩
  intro hz
  apply no_zero H hx hs hw hn
  intro k
  rcases hg k with h|rfl|h
  · exact Or.inl (he k h)
  · exact Or.inl hz
  exact Or.inr h

end ShortRoot
end Kpz.ThermalCurrent
