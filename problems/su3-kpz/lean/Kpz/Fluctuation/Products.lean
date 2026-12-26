import Kpz.Fluctuation.ReverseSweep

/-!
# Oriented rectangular rows on fluctuations

The adjoint row is obtained by reflecting both input and output and
negating the rapidity. This allows a finite product to use either
orientation independently at each step.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.Profile.Optical Kpz.Profile.Scatter.RectangleModule

variable {A : ℕ → Type} [∀ N, Fintype (A N)] [∀ N, DecidableEq (A N)] [∀ N, Nonempty (A N)]
  {a m : ℕ} {S : Kpz.LaxFamily.Setting m d}
  {s : ℕ → ℕ} {u : ℕ → ℝ} {r v : ℝ} {b : ℕ → ℤ}
  (D : ∀ N, RectangleModule (A N) d a (s N))
  (hS : IsDefiningSU S) (ha₁ : 1 ≤ a) (ha : a < d)

theorem rectangular_adjoint_strong (h : Scaling s u r v) :
    Propagates (fun N => ((D N).realGate S hS ha.le ha₁ (u N)).TrowA) := by
  intro X hX
  have hY := reflection_strong
    (rectangular_row_strong D hS ha₁ ha h.negative (reflection_strong hX))
  refine hY.congr (Eventually.of_forall fun N => ?_)
  let G := (D N).realGate S hS ha.le ha₁ (u N)
  let H := (D N).realGate S hS ha.le ha₁ (-u N)
  have hg : G.Rᴴ = -H.R := gate_inverse_formula _ _ _ _ _
  change Rf (H.Trow (Rf (X N))) = G.TrowA (X N)
  rw [← reverse_row hg,Rf_Rf]

theorem oriented_strong (i : Fin (d-1)) (o : Bool)
    (h : Scaling (fun N => s N + 1) u r v) :
    Propagates (fun N => orientedRow (rectangularRows S hS) ((i,s N),o) (u N)) := by
  have hi : i.val + 1 < d := by omega
  let E := fun N => exteriorRectangle (row_height (d := d) (i,s N)) (s N+1)
  intro X hX
  cases o <;> simp only [orientedRow,Bool.false_eq_true,↓reduceIte,rectangularRows]
  · have hy := rectangular_adjoint_strong (A := fun N => RectangleBasis hi.le (s N+1)) (s := fun N => s N+1) E hS (Nat.succ_pos _) hi h hX
    exact hy
  · have hy := rectangular_row_strong (A := fun N => RectangleBasis hi.le (s N+1)) (s := fun N => s N+1) E hS (Nat.succ_pos _) hi h hX
    exact hy

lemma Propagates.prod {ι : Type*} {U : ι → ℕ → Hs d →L[ℂ] Hs d}
    (h : ∀ i, Propagates (U i)) (l : List ι) :
    Propagates (fun N => (l.map fun i => U i N).prod) := by
  induction l with
  | nil => exact fun {_} h => h
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons]
    exact fun {_} hx => h i (ih hx)

end Kpz.Fluctuation
