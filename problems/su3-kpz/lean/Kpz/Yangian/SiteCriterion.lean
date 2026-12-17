import Kpz.Yangian.CartanSquare

/-!
# Computing the allowed bonds from one site

All root and highest-weight data are constructed from the matrices.
One and the same choice of data works for every direction and every
nonzero coefficient. The representation and bond in the conclusion
use the original normalization.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.RootConstruction

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    [NeZero d] [NeZero N]

theorem bond_iff_square (hV : 0 < V.cT) {y : Fin N → ℝ} (hy : y ≠ 0)
    {σ : ℝ} (hσ : σ ≠ 0) :
    (∃ k : Two d, Invariant V k ∧ kᴴ = k ∧ Test V k σ (V.act y)) ↔
      Nonempty (RationalSquare V) := by
  constructor
  · rintro ⟨k,hi,hh,ht⟩
    exact (rational_iff_commuting hV).mpr (commuting_of_test ht hi hh hV.ne' hy hσ)
  rintro ⟨Q⟩
  exact ⟨Q.interaction σ 0,Q.interaction_invariant _ _,Q.interaction_herm _ _,
    Q.interaction_test _ _ _⟩

theorem site_criterion (hV : 0 < V.cT) :
    ∃ (t : ℝ) (hp : 0 < t) (r : ℕ) (J K : Type) (_ : Fintype J) (_ : Fintype K)
      (R : RootBasis (Rescale.representation V hp.ne') (Fin r) J) (ρ : Fin r → ℝ)
      (D : SimpleRoots R K) (x : Matrix (Fin d) Unit ℂ) (f : K → ℕ)
      (H : D.HighestWeight f (x*xᴴ)),
      RootFrame R ρ ∧ Kpz.ThermalRegister.Casimir.FullRank R.rootWeight ∧
      R.HighestColumn H.ν x ∧ f ≠ 0 ∧ (∀ i j, D.m i j ≤ D.m i D.θ) ∧
      (∀ i j, ∃ z : ℤ, 2 * (R.rootWeight i ⬝ᵥ R.rootWeight j) =
        z * (R.rootWeight i ⬝ᵥ R.rootWeight i)) ∧
      (D.Allowed f ↔ Nonempty (RationalSquare V)) ∧
      (R.Commuting ↔ D.Allowed f) ∧
      ∀ (y : Fin N → ℝ), y ≠ 0 → ∀ σ : ℝ, σ ≠ 0 →
        ((∃ k : Two d, Invariant V k ∧ kᴴ = k ∧ Test V k σ (V.act y)) ↔ D.Allowed f) := by
  classical
  obtain ⟨t,hp,r,J,K₀,τ,κ,R,ρ,D,x,f,H,fr,hr,hx,hf,hd,hz⟩ := normalized_weights hV
  have hm : 0 < (Rescale.representation V hp.ne').cT := mul_pos (sq_pos_of_pos hp) hV
  obtain ⟨h₁,h₂⟩ := H.diagram_criterion hm fr hr hx hd hz
  have hu : D.Allowed f ↔ Nonempty (RationalSquare V) := by
    constructor
    · intro h
      obtain ⟨Q⟩ := h₁.mp h
      exact ⟨Rescale.original hp.ne' Q⟩
    intro h
    have hc : CommutingRoots V := (rational_iff_commuting hV).mp h
    exact h₂.mp (hc.rescale hp.ne' R)
  exact ⟨t,hp,r,J,K₀,τ,κ,R,ρ,D,x,f,H,fr,hr,hx,hf,hd,hz,hu,h₂,
    fun _ hy _ hσ => (bond_iff_square hV hy hσ).trans hu.symm⟩

end Kpz.Yangian.RootConstruction
