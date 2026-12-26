import Kpz.ThermalPressure.KernelFundamental
import Kpz.ThermalPressure.KernelFusion

/-!
# A physical family with exterior registers

Every rectangle of height at most `d` has a register in an exterior power.
The physical family built from these registers has the canonical gates,
and its registers are the exterior ones. The exchange of the spins of two
pairs of exterior registers costs at most a squared logarithm, so the rows
of this family are separated.
-/

noncomputable section

open Matrix Kpz.LaxFamily Kpz.Yangian Kpz.Profile Kpz.Profile.Scatter
open Kpz.ThermalState.Fusion Kpz.ThermalDefect Kpz.ThermalDefect.Slots
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Cut Kpz.CurrentBound

namespace Kpz.ThermalPressure.Kernel

section Exterior

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  (hS : IsDefiningSU S) {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))

/-- The row of the exterior register of a rectangle of height at most `d`. -/
def exteriorRow {a : ℕ} (ha : a ≤ d) (s : ℕ) : SpectralRow (square D hS (rank_bound site)) :=
  Channel.row _ (matches_chart (exteriorRectangle ha s) D hS ha (rank_bound site))
    (phases (exteriorRectangle ha s) D hS ha (rank_bound site))

/-- The exterior rows, with the column of height `d` beyond the top. -/
def extRow (a s : ℕ) : SpectralRow (square D hS (rank_bound site)) :=
  if ha : a ≤ d then exteriorRow hS D ha s else exteriorRow hS D (le_refl d) s

lemma extRow_eq {a : ℕ} (ha : a ≤ d) (s : ℕ) : extRow hS D a s = exteriorRow hS D ha s :=
  dif_pos ha

/-- The exterior register, as a register of the exterior row. -/
def extRep (a s : ℕ) (ha : a ≤ d) : RectangleModule (extRow hS D a s).Aux d a s :=
  cast (by rw [extRow_eq hS D ha s]; rfl) (exteriorRectangle ha s)

/-- A statement about the exterior register holds for its copy in any equal row. -/
lemma rep_transport {a s : ℕ} (ha : a ≤ d) {T : SpectralRow (square D hS (rank_bound site))}
    (e : T = exteriorRow hS D ha s)
    (h : RectangleModule (RectangleBasis ha s) d a s = RectangleModule T.Aux d a s)
    (P : ∀ T : SpectralRow (square D hS (rank_bound site)), RectangleModule T.Aux d a s → Prop)
    (hP : P (exteriorRow hS D ha s) (exteriorRectangle ha s)) :
    P T (cast h (exteriorRectangle ha s)) := by
  subst e
  exact hP

/-- A physical family whose registers are exterior, with the canonical gates and separated
pairs. Every statement about an exterior register is true for the register of the family. -/
theorem exterior_family :
    ∃ F : PhysicalFamily (square D hS (rank_bound site)) site, Canonical hS D F ∧
      (∀ v : Fin n → ℝ, DoubleRows.Separated (registers F) S v) ∧
      ∀ (i : RowIndex d) (P : ∀ T : SpectralRow (square D hS (rank_bound site)),
        RectangleModule T.Aux d (i.1.val+1) (i.2+1) → Prop),
        P (exteriorRow hS D (height_lt i).le (i.2+1)) (exteriorRectangle (height_lt i).le (i.2+1)) →
          P (F.row (i.1.val+1) (i.2+1)) (registers F i) := by
  have ht := rank_bound site
  obtain ⟨P,_,hp,hu⟩ := placement_exists D ht
  have hg (a s) (ha : a ≤ d) :
      (extRow hS D a s).U = gate (extRep hS D a s ha) D hS ha ht :=
    rep_transport hS D ha (extRow_eq hS D ha s) _
      (fun T R => T.U = gate R D hS ha ht) rfl
  have hc (a s) (ha : a ≤ d) :
      TopChannel (unitScale S.V) (unitScale (D.aux S hS ht)) D.ξ
        (extRep hS D a s ha) (extRow hS D a s).U := by
    rw [hg a s ha]
    exact channel _ hS ha ht D
  have hz (a s) (h : a = 0 ∨ d ≤ a ∨ s = 0) : (extRow hS D a s).U = fun _ => 1 := by
    by_cases ha : a ≤ d
    · rw [extRow_eq hS D ha s]
      exact Rectangular.trivial (exteriorRectangle ha s) D hS ha ht h
    · rw [extRow,dif_neg ha]
      exact Rectangular.trivial (exteriorRectangle (le_refl d) s) D hS le_rfl ht
        (Or.inr (Or.inl le_rfl))
  refine ⟨PhysicalFamily.ofPaths hp (fundamental_shift hS) (hu.carries hS ht) hu.top
    (extRow hS D) (extRep hS D) hc hz,hg,fun v => ?_,fun i P hP => rep_transport hS D
      (height_lt i).le (extRow_eq hS D (height_lt i).le (i.2+1)) _ P hP⟩
  obtain ⟨K,hK,hb⟩ := pair_separation (S.V.act_herm v) (S.V.trace_act v)
  refine ⟨K,hK,fun i u t hi => ?_⟩
  exact rep_transport hS D (height_lt i).le (extRow_eq hS D (height_lt i).le (i.2+1)) _
    (fun T R => normalizedHS (discrepancy (R.crossingUnitary (Nat.succ_pos _) (height_lt i) u u 0 t)
      (Braid.front _ (R.pairCharge (S.V.act v))) (Braid.back _ (R.pairCharge (S.V.act v))))
      ≤ K * Real.log (2*((i.2:ℝ)+1))^2) (hb i u t hi)

end Exterior

end Kpz.ThermalPressure.Kernel
