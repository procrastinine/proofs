import Kpz.ThermalCurrent.VertexPowerSite

/-!
# Graph labels from the highest weights of cominuscule products

A single coordinate suffices on the stable physical product. The
auxiliary product uses one coordinate for each orthogonal lowering
root, with no requirement that the two powers coincide.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Kpz.ThermalRegister Kpz.ThermalVertex

variable {L I J : Type} [Fintype L] [Fintype I] [Fintype J]
    {m s t : ℕ} {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ}
    {P : PairSpectrum A V J} {root : J}

namespace PowerSite

def level (ρ : L → ℝ) (ν : Fin (m+1) → L → ℝ) (s k : ℕ) : ℝ :=
  -(s:ℝ)*k + if h : k < m+1 then shift ρ ν ⟨k,h⟩ else 0

theorem level_gap (hs : 2*radius ρ ν < s) {k : ℕ} (hk : k+1 < m+1) :
    level ρ ν s (k+1) ≠ level ρ ν s k := by
  rw [level,level,dite_eq_left hk,dite_eq_left (show k < m+1 by omega),Nat.cast_add,Nat.cast_one]
  have h₁ := (abs_le.mp (shift_le ρ ν (⟨k+1,hk⟩))).2
  have h₂ := (abs_le.mp (shift_le ρ ν (⟨k,by omega⟩))).1
  intro h
  linarith

variable (D : PowerSite P root s ω ρ ν)

def chart (hs : 2*radius ρ ν < s) : Coordinates J Unit where
  pos j _ := (D.grade j).val
  axis _ := level ρ ν s
  base := P.x root
  gap j _ _ hk := level_gap hs (lt_of_le_of_lt hk (D.grade j).isLt)

theorem chart_matches (hs : 2*radius ρ ν < s) : (D.chart hs).Matches P where
  spectral j := by
    rw [D.eigen]
    simp only [Coordinates.value,chart,Fintype.sum_unique,level,dite_eq_left (D.grade j).isLt,
      Fin.eta]
    ring
  step i j e := by
    refine ⟨(),?_⟩
    rcases D.steps e with h|h
    · exact Or.inl ⟨h,fun _ h' => (h' (Subsingleton.elim _ _)).elim⟩
    exact Or.inr ⟨h,fun _ h' => (h' (Subsingleton.elim _ _)).elim⟩

theorem phases (hs : 2*radius ρ ν < s) :
    P.Labels root ((D.chart hs).labels root) := (D.chart_matches hs).phases root

end PowerSite

variable {γ : Type} [Fintype γ] [DecidableEq γ] [Nonempty α] [Nonempty γ]
    {B : Rep G γ} {Q : PairSpectrum A B J}

theorem AuxiliaryPair.of_cominuscule (D : Cominuscule Q s t I L) : AuxiliaryPair A B := by
  obtain ⟨j⟩ := Q.nonempty
  exact AuxiliaryPair.of_labels (D.phases j)

end Kpz.ThermalCurrent
