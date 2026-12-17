import Kpz.ThermalCurrent.VertexPowerJoint
import Kpz.Yangian.SectorMultiplicity

/-!
# Labels from the Levi highest spaces of one factor

Each joint highest vector restricts to a highest vector for the
roots orthogonal to the growing weight. A list of the possible
Levi highest weights therefore labels all sectors. One-dimensional
Levi highest spaces imply multiplicity one in the product.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace PowerPair

variable {I J : Type} [Fintype I] [Fintype J] {K : ℕ}
    {R : RootBasis V I J} {x : Matrix (Fin d) Unit ℂ} {ν : I → ℝ}

open PairSpectrum

variable {B : Rep G α} {F : Type} [Fintype F] {wt : F → I → ℝ}
    {P : PairSpectrum V B F} {H : I → Mat α} {E : J → Mat α} {ρ : I → ℝ}

variable [Nonempty J]

/-- A weight that occurs in the product must occur in the
corresponding Levi highest space. -/
theorem levi (h : RootFrame R ρ) (hx : R.HighestColumn ν x)
    (D : P.HighestSectors R H E wt) (j : F) :
    0 < Module.finrank ℂ (R.leviHighest H E ν (wt j - ν)) := by
  have : Nonempty {k // wt k = wt j} := ⟨⟨j,rfl⟩⟩
  exact lt_of_lt_of_le Nat.card_pos (D.levi_count h.positive.ne' hx _)

theorem distinct (h : RootFrame R ρ) (hx : R.HighestColumn ν x)
    (D : P.HighestSectors R H E wt)
    (hs : ∀ μ, Module.finrank ℂ (R.leviHighest H E ν μ) ≤ 1) :
    Function.Injective wt := by
  intro j k he
  have hl := (D.levi_count h.positive.ne' hx (wt k)).trans (hs _)
  classical
  rw [Nat.card_eq_fintype_card] at hl
  have : Subsingleton {i // wt i = wt k} := Fintype.card_le_one_iff_subsingleton.mp hl
  exact congrArg Subtype.val (Subsingleton.elim
    (⟨j,he⟩ : {i // wt i = wt k}) (⟨k,rfl⟩ : {i // wt i = wt k}))

theorem labels {T : Type} {μ : T → I → ℝ} (h : RootFrame R ρ)
    (hx : R.HighestColumn ν x) (D : P.HighestSectors R H E wt)
    (hl : ∀ η, 0 < Module.finrank ℂ (R.leviHighest H E ν η) → ∃ i, η = μ i) :
    ∃ f : F → T, ∀ j, wt j = ν + μ (f j) := by
  choose f hf using fun j => hl _ (levi h hx D j)
  exact ⟨f, fun j => by rw [← hf j]; abel⟩

theorem embedding {T : Type} {μ : T → I → ℝ} (h : RootFrame R ρ)
    (hx : R.HighestColumn ν x) (D : P.HighestSectors R H E wt)
    (hl : ∀ η, 0 < Module.finrank ℂ (R.leviHighest H E ν η) → ∃ i, η = μ i)
    (hs : ∀ η, Module.finrank ℂ (R.leviHighest H E ν η) ≤ 1) :
    ∃ f : F ↪ T, ∀ j, wt j = ν + μ (f j) := by
  obtain ⟨f,hf⟩ := labels h hx D hl
  have hi : Function.Injective f := by
    intro i j he
    apply distinct h hx D hs
    rw [hf,hf,he]
  exact ⟨⟨f,hi⟩,hf⟩

end PowerPair
end Kpz.ThermalCurrent
