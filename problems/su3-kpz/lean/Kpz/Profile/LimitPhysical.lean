import Kpz.Profile.LimitCollapse
import Kpz.Profile.ScatterStack
import Kpz.Profile.ScatterFluctuation

/-!
# The physical cut for a list of rectangles

The cut identities for the actual rectangular rows hold for every
finite length, all positive heights up to d, and arbitrary real
rapidities. Uniform separation of the rapidities is unnecessary
until the comparison with classical scattering.
-/
noncomputable section

open Filter Topology Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Cut

variable {α β : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] {d : ℕ} [NeZero d]


open Scatter Kpz.LaxFamily

variable {n : ℕ} (S : Kpz.LaxFamily.Setting n d) (hS : IsDefiningSU S)
  {q : Matrix (Fin d) (Fin d) ℂ}

lemma rectangle_boundary {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Nonempty β] {a s : ℕ} (R : RectangleModule ι d a s) (ha : a ≤ d) (ha₁ : 1 ≤ a)
    (u : ℝ) (hq : q.IsHermitian) (ht : trace q = 0)
    (f : Matrix ι ι ℂ →ₐ[ℂ] Matrix β β ℂ) (hf : ∀ A, (f A)ᴴ = f Aᴴ) :
    let G := R.realGate S hS ha ha₁ u
    Boundary q G.Trow (G.bn (R.action q) 0) (f (R.action q))
      (fun r => extend (Cfg d r) f G.Ug) := by
  obtain ⟨y,rfl⟩ := exists_site_charge hS hq ht
  exact single_boundary (R.realGate_charge S hS ha ha₁ u y) (R.action_herm hq)
    (R.trace_action_zero ha ht) (R.realGate_absorption S hS ha ha₁ u)
    (half_pos (Casimir.decrease_pos (Casimir.d_one S)
      (RectangleModule.positive_width ha₁ s) u)) zero_lt_one f hf

variable {a : α → ℕ} (ha : ∀ i, a i ≤ d) (ha₁ : ∀ i, 1 ≤ a i)
  (s : α → RowLabel) (N : ℝ)

def physicalRow (i : α) := (localGate S hS ha ha₁ s N i).Trow

def physicalCut (q : Matrix (Fin d) (Fin d) ℂ) (i : α) :=
  (localGate S hS ha ha₁ s N i).bn ((exteriorRectangle (ha i) (width N (s i))).action q) 0

def listRow (L : List α) := applyRows (physicalRow S hS ha ha₁ s N) L

def listCut (q : Matrix (Fin d) (Fin d) ℂ) (L : List α) :=
  transferred (physicalRow S hS ha ha₁ s N) (physicalCut S hS ha ha₁ s N q) L

theorem physical_boundary (hq : q.IsHermitian) (ht : trace q = 0)
    {L : List α} (hl : L.Nodup) :
    Boundary q (listRow S hS ha ha₁ s N L) (listCut S hS ha ha₁ s N q L)
      (exteriorCharge ha s N q L) (fun r => listUnitary S hS ha ha₁ s N r L) := by
  exact list_boundary (physicalRow S hS ha ha₁ s N) (physicalCut S hS ha ha₁ s N q)
    (fun i => localFactor (ExteriorSite ha s N) i
      ((exteriorRectangle (ha i) (width N (s i))).action q))
    (fun i r => rowUnitary S hS ha ha₁ s N r i)
    (fun i => rectangle_boundary S hS (exteriorRectangle (ha i) (width N (s i)))
      (ha i) (ha₁ i) _ hq ht _ (localFactor_adjoint (ExteriorSite ha s N) i))
    (fun _ _ h r => rowUnitary_spectator S hS ha ha₁ s N r h _) hl

theorem physical_mixed (hq : q.IsHermitian) (ht : trace q = 0) (hN : 0 < N)
    {L M : List α} (hl : (L ++ M).Nodup) :
    let W := blockUnitary (exteriorGates ha s N) L M
    ⟪listCut S hS ha ha₁ s N q L,listCut S hS ha ha₁ s N q M⟫_ℂ =
      tauA (Wᴴ * exteriorCharge ha s N q L * W * exteriorCharge ha s N q M) := by
  obtain ⟨hL,hM,hLM⟩ := List.nodup_append.mp hl
  have hd : L.Disjoint M := fun i hi hj => hLM i hi i hj rfl
  exact (physical_boundary S hS ha ha₁ s N hq ht hL).mixed
    (physical_boundary S hS ha ha₁ s N hq ht hM) (blockUnitary_star _ L M)
    (fun r => listUnitary_spectator S hS ha ha₁ s N r hd q)
    (fun r => listUnitary_spectator S hS ha ha₁ s N r hd.symm q)
    (fun r => listUnitary_exchange S hS ha ha₁ s N r hN hl)

end Kpz.Profile.Cut
