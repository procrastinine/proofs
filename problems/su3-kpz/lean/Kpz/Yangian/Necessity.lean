import Kpz.Yangian.LeviWeights
import Kpz.Yangian.F4

/-!
# Necessity of the highest-weight table

The proof starts from the one-direction test. The tensor product
argument excludes multiple support and repeated noncominuscule
labels. The checked Cartan subdiagrams and the alternating-square
argument then exclude every other unlisted fundamental weight.

The representation-theoretic input consists of the root coordinates,
the highest vector, the Cartan product and Levi embeddings, and
for the third node of F₄ the alternating-square realization. None of
these data asks for a commutator estimate or an eigenline of K.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped ComplexOrder

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J : Type*} [Fintype I] [Fintype J] {R : RootBasis V I J}
    {T : Dynkin} {D : DiagramData R T} {v : One d} {f : Fin T.rank → ℕ}

/-- The standard realization of the third F₄ fundamental representation
inside the alternating square of the 26, in orthonormal root coordinates. -/
structure ThirdF4 (V : Rep G (Fin d)) where
  basis : RootBasis V (Fin 4) (Fin 24)
  coordinates : F4.Coordinates basis
  faithful : ∀ i, basis.E i ≠ 0
  W : Rep G (Fin 26)
  A : RootBasis W (Fin 4) (Fin 24)
  positive : 0 < W.cT
  roots : ∀ i, A.E i ≠ 0
  weights : basis.w = A.w
  x : One 26
  weight : A.HasWeight x F4.ν
  nonzero : x ≠ 0
  highest : ∀ i, A.E i * x = 0
  last : Fin 24
  simple : A.rootWeight last = F4.δ
  v : One d
  wedge : Alternating basis v A x (A.F last * x)
  injective : Function.Injective wedge.L
  raise : ∀ i M, wedge.L (basis.E i * M) = total (A.E i) * wedge.L M
  cartan : ∀ a M, wedge.L (basis.H a * M) = total (A.H a) * wedge.L M

namespace ThirdF4

theorem obstruction (U : ThirdF4 V) (hV : 0 < V.cT) : ¬ U.basis.Commuting :=
  U.coordinates.not_commuting hV U.faithful U.positive U.roots U.weights U.weight U.nonzero
    U.highest U.simple U.wedge U.injective U.raise U.cartan

end ThirdF4

/-- The classification table, as a condition on a complete highest weight. -/
def Dynkin.InTable (T : Dynkin) (f : Fin T.rank → ℕ) : Prop :=
  ∃ i, 0 < f i ∧ f = Pi.single i (f i) ∧ T.Listed (i.val+1) (f i)

/-- The alternating-square input is needed only for the third
fundamental weight in type F₄. -/
def Dynkin.ThirdModel (T : Dynkin) (V : Rep G (Fin d)) (f : Fin T.rank → ℕ) : Prop :=
  T = .F4 → ∀ i : Fin T.rank, i.val+1 = 3 → f = Pi.single i 1 → Nonempty (ThirdF4 V)

theorem Test.in_table {h : Two d} {σ : ℝ} {y : Fin N → ℝ}
    (ht : Test V h σ (V.act y)) (hi : Invariant V h) (hh : hᴴ = h) (hV : 0 < V.cT)
    (hy : y ≠ 0) (hσ : σ ≠ 0) (H : D.HighestWeight f v) (P : D.HasProducts f v)
    (L : D.HasRestrictions f v) (F : T.ThirdModel V f) : T.InTable f := by
  have hc : R.Commuting := R.commuting_root_operators hi hh hV.ne' hy hσ ht
  obtain ⟨i,hfi,hf,hs⟩ := SimpleRoots.support H P hV (H.nontrivial hV.ne') hc
  refine ⟨i,hfi,hf,?_⟩
  rcases hs with hm | hm
  · rw [hm] at hf ⊢
    rcases Dynkin.fundamental_cases (T := T) (i := i.val+1) (by omega) i.isLt with
      hlist | hadj | ⟨he,h₃⟩
    · exact hlist
    · exact (DiagramData.no_adjoint_node H L hc hf hadj).elim
    obtain ⟨U⟩ := F he i h₃ hf
    exact (U.obstruction hV (U.basis.commuting_root_operators hi hh hV.ne' hy hσ ht)).elim
  rw [D.marks] at hm
  exact Dynkin.listed_mark hm _

end Kpz.Yangian
