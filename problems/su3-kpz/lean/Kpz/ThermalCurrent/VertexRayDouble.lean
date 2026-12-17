import Kpz.ThermalCurrent.VertexRayOverlap

/-!
# Two-level physical sites

A grading operator with spectral diameter strictly less than two has
at most two consecutive levels. Above the midpoint the raising
operator of every positive grade must vanish. Below the midpoint its
adjoint vanishes instead. This proves multiplicity one directly.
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

namespace SiteRay

variable {η ξ μ : L → ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ} {z w : Matrix Unit (Fin d) ℂ}


private lemma outside {D M : One d} {b t r : ℝ}
    (hn : ‖D - (t:ℂ) • 1‖ < 1) (he : D*X = (b:ℂ) • X)
    (ha : adM D M = (r:ℂ) • M) (hh : 1 ≤ |b+r-t|) : M * X = 0 := by
  by_contra h
  have hv : (D - (t:ℂ) • 1) * (M * X) = ((b+r-t:ℝ):ℂ) • (M*X) := by
    rw [ad_apply,sub_eq_iff_eq_add] at ha
    rw [sub_mul,smul_mul_assoc,one_mul,← mul_assoc D,ha,add_mul,smul_mul_assoc,
      mul_assoc M D,he,mul_smul_comm,Complex.ofReal_sub,Complex.ofReal_add,sub_smul,
      add_smul,add_comm]
  have hu := norm_mul_le (D - (t:ℂ) • 1) (M * X)
  rw [hv,norm_smul,Complex.norm_real,Real.norm_eq_abs] at hu
  exact (not_lt_of_ge hh) ((le_of_mul_le_mul_right hu (norm_pos_iff.mpr h)).trans_lt hn)

theorem two_level_signs
    (hg : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    {t : ℝ} (hn : ‖U.linearH ω - (t:ℂ) • 1‖ < 1) :
    CommonSigns U ω := by
  intro η ξ X Y hx hy he j
  rcases hg j with hj | hj
  · exact Or.inl ⟨hx.killed j hj,hy.killed j hj⟩
  change U.values ω j = 1 at hj
  have h₁ : U.linearH ω * X = ((ω ⬝ᵥ η:ℝ):ℂ) • X := hx.weight.linear ω
  have h₂ : U.linearH ω * Y = ((ω ⬝ᵥ η:ℝ):ℂ) • Y := by
    rw [he]
    exact hy.weight.linear ω
  rcases le_total t (ω ⬝ᵥ η) with h | h
  · have hp : 1 ≤ |ω ⬝ᵥ η + U.values ω j - t| := le_trans (by rw [hj]; linarith)
      (le_abs_self _)
    exact Or.inl ⟨outside hn h₁ (U.linearH_eig ω j) hp,
      outside hn h₂ (U.linearH_eig ω j) hp⟩
  have hp : 1 ≤ |ω ⬝ᵥ η + -U.values ω j - t| := le_trans (by rw [hj]; linarith)
    (neg_le_abs _)
  have ha : adM (U.linearH ω) (U.F j) = ((-U.values ω j:ℝ):ℂ) • U.F j := by
    rw [Complex.ofReal_neg,U.linearH_lower]
  exact Or.inr ⟨outside hn h₁ ha hp,outside hn h₂ ha hp⟩

theorem of_two_levels (h : RootFrame U ρ) (hx : U.HighestColumn μ x)
    (hw : Casimir.FullRank U.rootWeight)
    (hg : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    (hl : ∃ j, ω ⬝ᵥ U.rootWeight j = 1 ∧ U.rootWeight j ⬝ᵥ U.rootWeight j = 2)
    {t : ℝ} (hn : ‖U.linearH ω - (t:ℂ) • 1‖ < 1) :
    ∃ m : ℕ, ∃ ν : Fin (m+1) → L → ℝ, SiteRay U ω ρ ν :=
  of_signs h hx hw hg hl (two_level_signs hg hn)

end SiteRay
end Kpz.ThermalCurrent
