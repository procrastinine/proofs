import Kpz.Yangian.TorusLabels
import Kpz.Yangian.CartanCriterion

/-!
# Normal form for a site passing the Yangian test

A nonzero coefficient in one direction suffices. Changing the metric
puts the longest roots at squared length two, preserving the physical
site and direction after the corresponding change of coordinates.
The resulting root operators commute, and the highest vector provides
the nonzero dominant integral labels of the site.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.RootConstruction

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalCurrent

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : RootBasis V I J} {D : SimpleRoots R K} {ρ ν : I → ℝ}
    {v : One d} {x : Matrix (Fin d) Unit ℂ}

theorem normalized_weights [NeZero N] [NeZero d] (hV : 0 < V.cT) :
    ∃ (t : ℝ) (hp : 0 < t) (r : ℕ) (J K : Type) (_ : Fintype J) (_ : Fintype K)
      (R : RootBasis (Rescale.representation V hp.ne') (Fin r) J) (ρ : Fin r → ℝ)
      (D : SimpleRoots R K) (x : Matrix (Fin d) Unit ℂ) (f : K → ℕ)
      (H : D.HighestWeight f (x*xᴴ)),
      RootFrame R ρ ∧ Kpz.ThermalRegister.Casimir.FullRank R.rootWeight ∧
      R.HighestColumn H.ν x ∧ f ≠ 0 ∧ (∀ i j, D.m i j ≤ D.m i D.θ) ∧
      (∀ i j, ∃ z : ℤ, 2 * (R.rootWeight i ⬝ᵥ R.rootWeight j) =
        z * (R.rootWeight i ⬝ᵥ R.rootWeight i)) := by
  obtain ⟨t,hp,r,J,K₀,τ,κ,R,ρ,D,fr,hr,hd,hz⟩ := simple_roots V hV
  obtain ⟨ν,x,hx⟩ := fr.highest
  obtain ⟨f,H,he⟩ := site_labels fr D hx
  have hm : 0 < (Rescale.representation V hp.ne').cT := mul_pos (sq_pos_of_pos hp) hV
  exact ⟨t,hp,r,J,K₀,τ,κ,R,ρ,D,x,f,H,fr,hr,he.symm ▸ hx,H.nontrivial hm.ne',
    hd,hz⟩

theorem normalized_cartan [NeZero N] [NeZero d] (hV : 0 < V.cT) (hc : CommutingRoots V) :
    ∃ (t : ℝ) (hp : 0 < t) (r : ℕ) (J K : Type) (_ : Fintype J) (_ : Fintype K)
      (R : RootBasis (Rescale.representation V hp.ne') (Fin r) J) (ρ : Fin r → ℝ)
      (D : SimpleRoots R K) (x : Matrix (Fin d) Unit ℂ) (f : K → ℕ)
      (H : D.HighestWeight f (x*xᴴ)),
      RootFrame R ρ ∧ Kpz.ThermalRegister.Casimir.FullRank R.rootWeight ∧
      R.HighestColumn H.ν x ∧ f ≠ 0 ∧ R.Commuting ∧ (∀ i j, D.m i j ≤ D.m i D.θ) ∧
      (∀ i j, ∃ z : ℤ, 2 * (R.rootWeight i ⬝ᵥ R.rootWeight j) =
        z * (R.rootWeight i ⬝ᵥ R.rootWeight i)) := by
  obtain ⟨t,hp,r,J,K₀,τ,κ,R,ρ,D,x,f,H,fr,hr,hx,hf,hd,hz⟩ := normalized_weights hV
  exact ⟨t,hp,r,J,K₀,τ,κ,R,ρ,D,x,f,H,fr,hr,hx,hf,hc.rescale hp.ne' R,hd,hz⟩

theorem normalized_test (S : Setting N d) {σ : ℝ} {y : Fin N → ℝ}
    (ht : Test S.V S.h σ (S.V.act y)) (hy : y ≠ 0) (hσ : σ ≠ 0) :
    ∃ (t : ℝ) (hp : 0 < t) (r : ℕ) (J K : Type) (_ : Fintype J) (_ : Fintype K)
      (R : RootBasis (Rescale.setting S hp.ne').V (Fin r) J) (ρ : Fin r → ℝ)
      (D : SimpleRoots R K) (x : Matrix (Fin d) Unit ℂ) (f : K → ℕ)
      (H : D.HighestWeight f (x*xᴴ)),
      RootFrame R ρ ∧ Kpz.ThermalRegister.Casimir.FullRank R.rootWeight ∧
      R.HighestColumn H.ν x ∧ f ≠ 0 ∧ R.Commuting ∧ (∀ i j, D.m i j ≤ D.m i D.θ) ∧
      (∀ i j, ∃ z : ℤ, 2 * (R.rootWeight i ⬝ᵥ R.rootWeight j) =
        z * (R.rootWeight i ⬝ᵥ R.rootWeight i)) ∧
      Test (Rescale.setting S hp.ne').V S.h (t^2 * σ) (S.V.act y) ∧
      t^2 * σ ≠ 0 ∧ t⁻¹ • y ≠ 0 ∧
      (Rescale.setting S hp.ne').V.act (t⁻¹ • y) = S.V.act y := by
  have : NeZero N := ⟨S.N_pos.ne'⟩
  have : NeZero d := ⟨by have := S.two_le; omega⟩
  obtain ⟨t,hp,r,J,K₀,τ,κ,R,ρ,D,x,f,H,fr,hr,hx,hf,hc,hd,hz⟩ :=
    normalized_cartan S.cV_pos (commuting_of_test ht S.h_inv S.h_herm S.cV_pos.ne' hy hσ)
  let A := Rescale.setting S hp.ne'
  have hg : Test A.V S.h (t^2 * σ) (S.V.act y) := Rescale.test hp.ne' ht
  have hun : A.V.act (t⁻¹ • y) = S.V.act y := Rescale.observable hp.ne' _ _
  have hy' := smul_ne_zero (inv_ne_zero hp.ne') hy
  have hσ' := mul_ne_zero (pow_ne_zero 2 hp.ne') hσ
  exact ⟨t,hp,r,J,K₀,τ,κ,R,ρ,D,x,f,H,fr,hr,hx,hf,
    hc,hd,hz,hg,hσ',hy',hun⟩

end Kpz.Yangian.RootConstruction
