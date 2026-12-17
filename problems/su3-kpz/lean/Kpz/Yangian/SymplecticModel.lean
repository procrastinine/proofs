import Kpz.Yangian.HighestDominance
import Kpz.Yangian.PrimitiveSquare
import Kpz.Yangian.SymplecticCasimir
import Kpz.Yangian.SymplecticLevi

/-!
# The symplectic square from single-site representation data

Start with an arbitrary decomposition into irreducible sectors
of definite swap parity. The list of weights, their multiplicities
and their swap signs are all determined by the primitive exterior
model, the exterior Pieri rule and the symplectic root coordinates.
Evaluating the quadratic Casimir and applying the spin selection
rule then constructs the rational phases.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian

variable {N d n r l m : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {J : Type*} [Fintype J] {S : TensorSquare V J}

/-- The symplectic root convention and the standard realization of
the r-th fundamental as primitive r-forms. The constituent function
wt is arbitrary subject to highest-weight and Casimir equations. -/
structure SymplecticModel (S : TensorSquare V J) (n r l m : ℕ) where
  R : RootBasis V (Fin n) (Fin l)
  δ : ℝ
  pos : 0 < δ
  norm : δ^2 = 1/2
  height : Fin n → ℝ
  positive : ∀ i, 0 < R.values height i
  roots : ∀ i, Columns.symplecticRoot δ (R.rootWeight i)
  differences : ∀ a b : Fin n, a < b → ∃ i, R.E i ≠ 0 ∧
    R.rootWeight i = Pi.single a δ - Pi.single b δ
  x : Matrix (Fin d) Unit ℂ
  site : R.HighestColumn (Columns.fundamental n δ r) x
  restriction : Columns.PieriData R δ r
  exterior : PrimitiveModel R δ r m
  wt : J → Fin n → ℝ
  sectors : S.pair.HighestSectors R R.H R.E wt
  casimir : ∀ j, S.C j = wt j ⬝ᵥ wt j + 2 * (Columns.rho n δ ⬝ᵥ wt j)

namespace SymplecticModel

variable (D : SymplecticModel S n r l m) (hV : 0 < V.cT)
include hV

theorem multiplicity_one : Function.Injective D.wt :=
  D.restriction.distinct hV.ne' D.site D.sectors

theorem columns (j : J) :
    ∃ u v, v ≤ u ∧ u ≤ r ∧ r+v ≤ n ∧ D.wt j = Columns.weight n D.δ u v ∧
      S.ε j = (-1 : ℝ)^((r-u+v)%2) := by
  have hd := RootBasis.ordered_coordinates D.sectors hV D.pos D.differences j
  obtain ⟨u,v,hv,hu,hn,hw⟩ :=
    D.restriction.columns hV.ne' D.site D.sectors D.pos j hd
  obtain ⟨k,hk,hs⟩ := D.exterior.occurs D.sectors hv hu hn
  have he := D.multiplicity_one hV (hw.trans hk.symm)
  exact ⟨u,v,hv,hu,hn,hw,he.symm ▸ hs⟩

/-- The complete list of constituents and their signs. The left
side uses the chosen decomposition and the right side only n,r
and the root scale. -/
theorem square_iff (μ : Fin n → ℝ) (β : ℝ) :
    (∃ j, D.wt j = μ ∧ S.ε j = β) ↔
      ∃ u v, v ≤ u ∧ u ≤ r ∧ r+v ≤ n ∧ μ = Columns.weight n D.δ u v ∧
        β = (-1 : ℝ)^((r-u+v)%2) := by
  constructor
  · rintro ⟨j,rfl,rfl⟩
    exact D.columns hV j
  rintro ⟨u,v,hv,hu,hn,rfl,rfl⟩
  exact D.exterior.occurs D.sectors hv hu hn

include D in
theorem square : Nonempty (SymplecticSquare S n r) := by
  choose u v hv hu hn hw hs using D.columns hV
  let M : SymplecticWeights S n r := {
    u := u
    v := v
    low := hv
    upper := hu
    width := fun j => (Nat.add_le_add_right (hu j) _).trans (hn j)
    parity := hs
    casimir := by
      intro j
      rw [D.casimir, hw j]
      exact Columns.casimir D.norm (hv j) ((Nat.add_le_add_right (hu j) _).trans (hn j)) }
  refine ⟨M.ofHighest hV.ne' D.pos ⟨l,D.R,D.R.H,D.R.E,D.height,?_,D.positive,D.roots⟩⟩
  change S.pair.HighestSectors D.R D.R.H D.R.E (fun j => Columns.weight n D.δ (u j) (v j))
  rw [← funext hw]
  exact D.sectors

end SymplecticModel

end Kpz.Yangian
