import Kpz.ThermalCurrent.VertexRayOrder
import Kpz.Yangian.SymplecticLevi

/-!
# A grading for symplectic fundamental representations

Scale the orthogonal coordinate axes by δ, with δ² = 1/2. The sum of
the scaled axes gives grade one on the sums (including doubled axes)
and grade zero on the differences. The first coordinate functional
is nonnegative on all positive roots.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


open Kpz.ThermalRegister.Casimir Kpz.Yangian.Columns
open scoped ComplexOrder

variable {N d n r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {J : Type} [Fintype J] {U : RootBasis V (Fin n) J}
    {ρ μ η ξ : Fin n → ℝ} {δ : ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ}

/-- Positive roots in the symplectic coordinate convention. -/
structure SymplecticFrame (U : RootBasis V (Fin n) J) (δ : ℝ) : Prop where
  pos : 0 < δ
  norm : δ^2 = 1/2
  roots : ∀ j, symplecticRoot δ (U.rootWeight j)
  differences : ∀ a b : Fin n, a < b → ∃ j, U.rootWeight j = Pi.single a δ - Pi.single b δ
  long : ∀ a : Fin n, ∃ j, U.rootWeight j = Pi.single a δ + Pi.single a δ

namespace SymplecticFrame

variable {i j : Fin n} (D : SymplecticFrame U δ)

lemma long_sq (δ : ℝ) (i : Fin n) (h : δ^2 = 1/2) :
    (Pi.single i δ + Pi.single i δ) ⬝ᵥ (Pi.single i δ + Pi.single i δ) = (2:ℝ) := by
  rw [add_dotProduct,single_dotProduct,Pi.add_apply,Pi.single_eq_same]
  nlinarith

lemma diff_sq (δ : ℝ) (h : δ^2 = 1/2) (hi : i ≠ j) :
    (Pi.single i δ - Pi.single j δ) ⬝ᵥ (Pi.single i δ - Pi.single j δ) = (1:ℝ) := by
  rw [sub_dotProduct,single_dotProduct,single_dotProduct,Pi.sub_apply,Pi.sub_apply,
    Pi.single_eq_same,Pi.single_eq_same,Pi.single_eq_of_ne hi,Pi.single_eq_of_ne hi.symm]
  nlinarith

lemma grade_plus (δ : ℝ) (i j : Fin n) (h : δ^2 = 1/2) :
    (fun _ => δ) ⬝ᵥ (Pi.single i δ + Pi.single j δ) = 1 := by
  rw [dotProduct_comm,add_dotProduct,single_dotProduct,single_dotProduct]
  nlinarith

lemma grade_minus (δ : ℝ) (i j : Fin n) :
    (fun _ => δ) ⬝ᵥ (Pi.single i δ - Pi.single j δ) = 0 := by
  rw [dotProduct_comm,sub_dotProduct,single_dotProduct,single_dotProduct,sub_self]

include D

lemma full : FullRank U.rootWeight := by
  intro u hu
  funext i
  obtain ⟨j,hj⟩ := D.long i
  have ht := hu j
  rw [hj,dotProduct_comm,add_dotProduct,single_dotProduct] at ht
  exact (mul_eq_zero.mp (show δ*u i = 0 by linarith)).resolve_left D.pos.ne'

lemma grading (j : J) :
    (fun _ => δ) ⬝ᵥ U.rootWeight j = 0 ∨ (fun _ => δ) ⬝ᵥ U.rootWeight j = 1 := by
  obtain ⟨i,k,h | h⟩ := D.roots j
  · exact Or.inr (by rw [h]; exact grade_plus _ _ _ D.norm)
  exact Or.inl (by rw [h,grade_minus])

lemma normal [NeZero n] :
    ∃ j, (fun _ => δ) ⬝ᵥ U.rootWeight j = 1 ∧ U.rootWeight j ⬝ᵥ U.rootWeight j = 2 := by
  obtain ⟨j,hj⟩ := D.long 0
  exact ⟨j,by rw [hj]; exact grade_plus _ _ _ D.norm,by rw [hj]; exact long_sq _ _ D.norm⟩

lemma ordered (H : RootFrame U ρ) {k : J}
    (he : U.rootWeight k = Pi.single i δ - Pi.single j δ) : i < j := by
  obtain ⟨u,hu⟩ := H.chamber
  have hk : 0 < u ⬝ᵥ U.rootWeight k := hu k
  rw [he] at hk
  rcases lt_trichotomy i j with h | rfl | h
  · exact h
  · rw [sub_self,dotProduct_zero] at hk
    exact hk.false.elim
  obtain ⟨l,hl⟩ := D.differences _ _ h
  have ht : 0 < u ⬝ᵥ U.rootWeight l := hu l
  rw [hl,← neg_sub,dotProduct_neg] at ht
  linarith

lemma first [NeZero n] (H : RootFrame U ρ) (j : J) : 0 ≤ U.rootWeight j 0 := by
  have hδ := D.pos
  obtain ⟨a,b,h | h⟩ := D.roots j
  · rw [h,Pi.add_apply,Pi.single_apply,Pi.single_apply]
    split_ifs <;> positivity
  have hn : (0:Fin n) ≠ b := ne_of_lt (lt_of_le_of_lt (Fin.zero_le _) (D.ordered H h))
  rw [h,Pi.sub_apply,Pi.single_eq_of_ne hn,sub_zero,Pi.single_apply]
  split <;> positivity

end SymplecticFrame
end Kpz.ThermalCurrent
