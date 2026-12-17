import Kpz.ThermalCurrent.VertexRayShort

/-!
# The odd orthogonal spinor

In type B the first coordinate is a short positive root. Its value
on the spinor highest weight is one half, and its value on a positive
root is zero or one. This gives the required grading directly from the
ordinary orthogonal root coordinates.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


open Kpz.ThermalRegister.Casimir
open scoped ComplexOrder

variable {N d n r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {J : Type} [Fintype J] {U : RootBasis V (Fin n) J}
    {ρ μ η ξ : Fin n → ℝ} {δ : ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ}

/-- Positive roots of type B with long roots of squared length two. -/
structure OddFrame (U : RootBasis V (Fin n) J) : Prop where
  roots : ∀ j, (∃ a, U.rootWeight j = Pi.single a 1) ∨
    ∃ a b : Fin n, a < b ∧ (U.rootWeight j = Pi.single a 1 + Pi.single b 1 ∨
      U.rootWeight j = Pi.single a 1 - Pi.single b 1)
  short : ∀ a : Fin n, ∃ j, U.rootWeight j = Pi.single a 1
  differences : ∀ a b : Fin n, a < b → ∃ j, U.rootWeight j = Pi.single a 1 - Pi.single b 1

namespace OddFrame

variable (D : OddFrame U)
include D

lemma full : FullRank U.rootWeight := by
  intro u hu
  funext a
  obtain ⟨j,hj⟩ := D.short a
  simpa only [hj,dotProduct_single,mul_one,Pi.zero_apply] using hu j

lemma grading [NeZero n] (j : J) :
    Pi.single (0:Fin n) (1:ℝ) ⬝ᵥ U.rootWeight j = 0 ∨
      Pi.single (0:Fin n) (1:ℝ) ⬝ᵥ U.rootWeight j = 1 := by
  rw [single_dotProduct,one_mul]
  rcases D.roots j with ⟨a,ha⟩ | ⟨a,b,h,ha⟩
  · rw [ha,Pi.single_apply]
    split <;> simp
  have hb : (0:Fin n) ≠ b := ne_of_lt (lt_of_le_of_lt (Fin.zero_le _) h)
  rcases ha with he|he <;>
    simp only [he,Pi.add_apply,Pi.sub_apply,Pi.single_eq_of_ne hb,add_zero,sub_zero] <;>
    rw [Pi.single_apply] <;> split <;> simp

theorem site [NeZero n] (H : RootFrame U ρ) (hn : 2 ≤ n)
    (hx : U.HighestColumn (fun _ => 1/2) x) :
    ∃ m : ℕ, ∃ ν : Fin (m+1) → Fin n → ℝ, SiteRay U (Pi.single 0 1) ρ ν := by
  obtain ⟨q,hq⟩ := D.short 0
  rw [← hq]
  refine SiteRay.of_root H hx (q:=q) (by rw [hq]; exact D.grading) ?_ D.full ?_
  · rw [hq,single_dotProduct]; norm_num
  let a : Fin n := ⟨1,by omega⟩
  have ha : (0:Fin n) < a := by exact Fin.mk_lt_mk.mpr Nat.zero_lt_one
  obtain ⟨k,hk⟩ := D.differences _ _ ha
  refine ⟨k,?_⟩
  rw [hq,hk,sub_dotProduct,single_dotProduct,single_dotProduct,Pi.sub_apply,Pi.sub_apply,
    Pi.single_eq_same,Pi.single_eq_same,Pi.single_eq_of_ne ha.ne,Pi.single_eq_of_ne ha.ne.symm]
  norm_num

end OddFrame
end Kpz.ThermalCurrent
