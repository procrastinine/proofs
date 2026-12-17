import Kpz.Yangian.NumberedShort
import Kpz.Yangian.SiteCriterion

/-!
# The highest-weight table in Bourbaki numbering

The normalized Cartan matrix and marks translate the intrinsic
one-node rule into the named list. No decomposition of any tensor
power or restriction to a subalgebra is required.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent
open Kpz.ThermalRegister.Casimir
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J : Type} [Fintype I] [Fintype J] {R : RootBasis V I J}
    {ρ : I → ℝ} {v : One d} {x : Matrix (Fin d) Unit ℂ}
    {T : Dynkin} {D : DiagramData R T} {f : Fin T.rank → ℕ}


namespace Dynkin

lemma listed_iff (T : Dynkin) (i : Fin T.rank) (p : ℕ) :
    T.Listed (i.val+1) p ↔ T.mark (i.val+1) = 1 ∨
      (p = 1 ∧ T.squareLength (i.val+1) < 2 ∧ ¬(T = .F4 ∧ i.val+1 = 3)) := by
  have hi := i.isLt
  cases T <;> simp only [rank,Listed,mark,squareLength] at * <;>
    (try split_ifs) <;> norm_num <;> omega

end Dynkin

namespace DiagramData

theorem allowed_iff (D : DiagramData R T) (fr : RootFrame R ρ) (f : Fin T.rank → ℕ) :
    D.Allowed f ↔ T.InTable f := by
  simp only [SimpleRoots.Allowed,Dynkin.InTable,Dynkin.listed_iff,D.marks,D.lengths fr,
    D.inner_iff fr]
  constructor
  · rintro ⟨i,hi,hf,hm⟩
    refine ⟨i,hi,?_,hm⟩
    ext j
    by_cases hj : j = i
    · simp [hj]
    simp [hf j hj,hj]
  rintro ⟨i,hi,hf,hm⟩
  exact ⟨i,hi,fun j hj => by simpa only [Pi.single_eq_of_ne hj] using congrFun hf j,hm⟩

variable [NeZero d] [NeZero N]

/-- For the actual site's normalized root data the entire classification
is a condition on the numbered highest weight. -/
theorem numbered_sites (D : DiagramData R T) (H : D.HighestWeight f v)
    (hV : 0 < V.cT) (fr : RootFrame R ρ)
    (full : FullRank R.rootWeight) (hx : R.HighestColumn H.ν x)
    (hd : ∀ i j, D.m i j ≤ D.m i D.θ) :
    (T.InTable f ↔ Nonempty (RationalSquare V)) ∧
    (R.Commuting ↔ T.InTable f) ∧
    ∀ (y : Fin N → ℝ), y ≠ 0 → ∀ σ : ℝ, σ ≠ 0 →
      ((∃ k : Two d, Invariant V k ∧ kᴴ = k ∧ Test V k σ (V.act y)) ↔ T.InTable f) := by
  have hz (j k : J) : ∃ z : ℤ, 2 * (R.rootWeight j ⬝ᵥ R.rootWeight k) =
      z * (R.rootWeight j ⬝ᵥ R.rootWeight j) := by
    obtain ⟨z,h,_⟩ := SimpleRoots.reflect_root fr j k
    exact ⟨z,h⟩
  obtain ⟨h₁,h₂⟩ := H.diagram_criterion hV fr full hx hd hz
  rw [D.allowed_iff fr] at h₁ h₂
  exact ⟨h₁,h₂,fun _ hy _ hσ => (RootConstruction.bond_iff_square hV hy hσ).trans h₁.symm⟩

end DiagramData
end Kpz.Yangian
