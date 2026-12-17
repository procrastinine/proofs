import Kpz.ThermalCurrent.VertexGradeLabels
import Kpz.ThermalRegister.RootBuffer
import Kpz.ThermalRegister.BlockReality
import Kpz.ThermalVertex.Graph

/-!
# Finite data for the graded upper bound

A normalized graph gives the physical gate and its tracial
absorption time for each width. The estimates on grades, spin
variance, dimensions, dual coordinates, absorption time and
reality are needed only for sufficiently large widths.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Sparse Kpz.ThermalRegister Kpz.ThermalVertex

variable {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] [∀ s, Nonempty (ι s)]
    {A₀ : ∀ s, Rep S.𝔤 (ι s)} {X : ∀ s, 1 ≤ s → AbsorbingGraph S (A₀ s)}
    {τ β : ℝ} {y v : Fin N → ℝ}

/-- An auxiliary interchange can be specified by rational labels or
directly by a continuous unitary solution of the intertwining equation. -/
def AuxiliaryPair {γ : Type} [Fintype γ] [DecidableEq γ] (A : Rep G α) (B : Rep G γ) : Prop :=
  ∃ U : ℝ → PairM α γ, Continuous U ∧ (∀ u, GateAt A B u (U u)) ∧ ∀ u, (U u)ᴴ * U u = 1

theorem AuxiliaryPair.of_labels [Nonempty α] {γ : Type} [Fintype γ] [DecidableEq γ]
    {B : Rep G γ} {J : Type*} [Fintype J] {P : PairSpectrum A B J}
    {root : J} {z : ℝ → J → ℂ} (h : P.Labels root z) : AuxiliaryPair A B :=
  ⟨_,h.continuous_op,h.gate,fun u => (h.unitary u).1⟩

/-- The physical conjugation need only fix one nonzero test spin. -/
def GradedReal (S : Kpz.LaxFamily.Setting N d) (A : Rep S.𝔤 α) : Prop :=
  ∃ (y : Fin N → ℝ) (W : Mat α) (U : One d), y ≠ 0 ∧ W * Wᴴ = 1 ∧ U * Uᴴ = 1 ∧
    twist (U ⊗ₖ U) S.h = S.h ∧ twist U (S.V.act y) = S.V.act y ∧
    twist (W ⊗ₖ U) (pairX A S.V) = pairX A S.V

structure GradedHyp (X : ∀ s, 1 ≤ s → AbsorbingGraph S (A₀ s)) : Prop where
  growth : ∃ lo hi : ℝ, 0 < lo ∧ ∀ᶠ s : ℕ in atTop,
    lo*(s:ℝ)^2 ≤ (A₀ s).cT ∧ (A₀ s).cT ≤ hi*(s:ℝ)^2
  grades : ∃ δ B : ℝ, ∃ L : ℕ, 0 < δ ∧ 0 ≤ B ∧ ∀ᶠ s : ℕ in atTop, ∀ hs,
    ∃ g : (X s hs).J → ℕ, g (X s hs).root = 0 ∧
      (∀ ⦃i j⦄, (X s hs).P.graph.Adj i j → g i = g j + 1 ∨ g j = g i + 1) ∧
      Fintype.card (X s hs).J ≤ L ∧ ∀ j, |(X s hs).P.x j -
        ((X s hs).P.x (X s hs).root - δ*s*g j)| ≤ B
  reality : ∀ᶠ s in atTop, GradedReal S (A₀ s)
  dimension : ∃ p : ℕ, ∀ᶠ s : ℕ in atTop, Fintype.card (ι s) ≤ (s+1)^p
  dual : ∃ (I : Type) (_ : Fintype I) (κ : ℝ) (q : I → ℝ), 0 < κ ∧ (∀ i, 0 < q i) ∧
    ∀ᶠ s in atTop, DualChart (A₀ s) s κ q
  absorption : ∃ T : ℝ, 0 < T ∧ ∀ᶠ s : ℕ in atTop, ∀ hs,
    (X s hs).M ≤ T*(s:ℝ)^2*Real.log (2*s)
  exchange : ∀ s t, 1 ≤ s → s < t → AuxiliaryPair (A₀ s) (A₀ t)

/-- The spin variance controls the largest scaled eigenvalue, including
the constant offset of the grades. -/
theorem GradedHyp.clusters (hf : GradedHyp X) :
    ∃ δ B : ℝ, ∃ L : ℕ, 0 < δ ∧ 0 ≤ B ∧ ∀ᶠ s : ℕ in atTop, ∀ hs, ∃ g,
      GradeClusters (X s hs).P g ((X s hs).gate 0) (δ*s) B L ∧
        ∀ ⦃i j⦄, (X s hs).P.graph.Adj i j → g i = g j + 1 ∨ g j = g i + 1 := by
  obtain ⟨δ,B,L,hδ,hB,hg⟩ := hf.grades
  obtain ⟨lo,hi,_,ha⟩ := hf.growth
  let C := Real.sqrt ((N:ℝ) * hi) / δ
  refine ⟨δ,max B (C * Turn.cost S.V),L,hδ,hB.trans (le_max_left ..),?_⟩
  filter_upwards [hg,ha] with s h hA hs
  obtain ⟨g,h₀,he,hl,hx⟩ := h hs
  have hc : Real.sqrt ((N:ℝ) * (A₀ s).cT) ≤ C * (δ*s) := by
    have hh := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hA.2
      (Nat.cast_nonneg N : (0:ℝ) ≤ N))
    rw [← mul_assoc,Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)] at hh
    exact hh.trans_eq (by dsimp [C]; field_simp)
  exact ⟨g,GradeClusters.of_labels (X s hs).labels h₀ he hl (by positivity) hc hx,he⟩

end Kpz.ThermalCurrent
