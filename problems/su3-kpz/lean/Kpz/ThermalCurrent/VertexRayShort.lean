import Kpz.ThermalCurrent.VertexRayOverlap
import Kpz.ThermalCurrent.VertexRayOrder

/-!
# Grading by a root

When the grading weight is itself a root, reflection turns the highest
grade into a bound in both directions. A highest grade below one then
forces each Levi constituent to be extremal. The short root selecting
the first coordinate on the odd orthogonal spinor has highest grade
one half.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Reduction Kpz.ThermalVertex Kpz.ThermalRegister

variable {I I₀ L J : Type} [Fintype I] [Fintype I₀] [Fintype L] [Fintype J]
    {m s t : ℕ} {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ}
    {Γ : LongRoots I L} {Γ₀ : LongRoots I₀ L}
    {U : RootBasis V L J} {W : Rep G (Fin n)} {R : RootBasis W L J}

open Extreme
open scoped ComplexOrder

namespace SiteRay

variable {η ξ μ : L → ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ} {z w : Matrix Unit (Fin d) ℂ}


variable (H : RootFrame U ρ) (hx : U.HighestColumn μ x)
    {q : J} (hg : ∀ j, U.rootWeight q ⬝ᵥ U.rootWeight j = 0 ∨
      U.rootWeight q ⬝ᵥ U.rootWeight j = 1)

include H hx hg

lemma root_range (hw : U.HasWeight X η) (hn : X ≠ 0) :
    |U.rootWeight q ⬝ᵥ η| ≤ U.rootWeight q ⬝ᵥ μ := by
  have : Nonempty J := ⟨q⟩
  have hp (j : J) : 0 ≤ U.rootWeight q ⬝ᵥ U.rootWeight j := by
    rcases hg j with h|h <;> simp [h]
  obtain ⟨k,hk,Y,hy,hw'⟩ := StringWeight.reflect H q hw hn
  have hb := StringWeight.below H.positive.ne' hx hp hw' hy
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,← hk] at hb
  exact abs_le.mpr ⟨by linarith,StringWeight.below H.positive.ne' hx hp hw hn⟩

theorem root_signs (ht : U.rootWeight q ⬝ᵥ μ < 1) :
    CommonSigns U (U.rootWeight q) := by
  have up (j : J) (hj : U.rootWeight q ⬝ᵥ U.rootWeight j = 1)
      {η : L → ℝ} {Z : One d} (hz : U.HasWeight Z η)
      (he : 0 ≤ U.rootWeight q ⬝ᵥ η) : U.E j * Z = 0 := by
    by_contra hn
    have h := root_range H hx hg (StringWeight.step (U.adjoint_raise j) hz) hn
    rw [dotProduct_add,hj] at h
    linarith [le_abs_self (U.rootWeight q ⬝ᵥ η + 1)]
  have down (j : J) (hj : U.rootWeight q ⬝ᵥ U.rootWeight j = 1)
      {η : L → ℝ} {Z : One d} (hz : U.HasWeight Z η)
      (he : U.rootWeight q ⬝ᵥ η ≤ 0) : U.F j * Z = 0 := by
    by_contra hn
    have h := root_range H hx hg (hz.lower j) hn
    rw [dotProduct_sub,hj] at h
    linarith [neg_le_abs (U.rootWeight q ⬝ᵥ η - 1)]
  intro η ξ X Y hX hY he j
  rcases hg j with hj|hj
  · exact Or.inl ⟨hX.killed j hj,hY.killed j hj⟩
  rcases le_total 0 (U.rootWeight q ⬝ᵥ η) with hp|hp
  · exact Or.inl ⟨up j hj hX.weight hp,up j hj hY.weight (hp.trans_eq he)⟩
  exact Or.inr ⟨down j hj hX.weight hp,down j hj hY.weight (he.symm.trans_le hp)⟩

theorem of_root (ht : U.rootWeight q ⬝ᵥ μ < 1)
    (hw : Casimir.FullRank U.rootWeight)
    (hl : ∃ j, U.rootWeight q ⬝ᵥ U.rootWeight j = 1 ∧
      U.rootWeight j ⬝ᵥ U.rootWeight j = 2) :
    ∃ m : ℕ, ∃ ν : Fin (m+1) → L → ℝ, SiteRay U (U.rootWeight q) ρ ν :=
  of_signs H hx hw hg hl (root_signs H hx hg ht)

end SiteRay
end Kpz.ThermalCurrent
