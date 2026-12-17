import Kpz.ThermalDefect.RectangularSquare
import Kpz.Profile.ScatterCompression
import Kpz.ThermalDefect.SlotMatrices

/-!
# The full family of rectangular probes

Start with a single physical spin. Auxiliary representations are
obtained from exterior columns, including the scalar boundary rows.
The same embedding of the physical spin works for every probe.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.Profile Kpz.Profile.Scatter
open Kpz.Profile.Scatter.Sectors Kpz.ThermalState.Fusion
open Kpz.ThermalPressure Kpz.Profile.Cut Kpz.CurrentBound

namespace Kpz.ThermalDefect.Slots.Rectangular

variable {n d p a s b m : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  (B : RectangleModule (Fin p) d b m) (hS : IsDefiningSU S) (hb : b ≤ d)

include hS hb in
lemma new_row (a s : ℕ) :
    ∃ T : SpectralRow (square B hS hb),
      (∀ ha : a ≤ d, ∃ R : RectangleModule T.Aux d a s, T.U = gate R B hS ha hb) ∧
      (a = 0 ∨ d ≤ a ∨ s = 0 → T.U = fun _ => 1) := by
  by_cases ha : a ≤ d
  · let R := exteriorRectangle ha s
    refine ⟨Channel.row _ (matches_chart R B hS ha hb) (phases R B hS ha hb),
      fun _ => ⟨R,rfl⟩,?_⟩
    exact trivial R B hS ha hb
  let R := exteriorRectangle (le_refl d) s
  refine ⟨Channel.row _ (matches_chart R B hS le_rfl hb) (phases R B hS le_rfl hb),
    fun h => (ha h).elim,fun _ => ?_⟩
  exact trivial R B hS le_rfl hb (Or.inr (Or.inl le_rfl))

variable {site : RowIndex d}

omit [NeZero d] in
lemma rank_bound (i : RowIndex d) : i.1.val+1 ≤ d := by
  have := i.1.isLt
  omega

variable (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))

def Canonical (F : PhysicalFamily (square D hS (rank_bound site)) site) :=
  ∀ a s (ha : a ≤ d),
    (F.row a s).U = gate (F.rep a s ha) D hS ha (rank_bound site)

theorem physical_family :
    ∃ F : PhysicalFamily (square D hS (rank_bound site)) site, Canonical hS D F := by
  have ht := rank_bound site
  obtain ⟨P,_,hp,hu⟩ := placement_exists D ht
  choose rows hrows hz using new_row D hS ht
  choose reps hg using hrows
  have hc (a s) (ha : a ≤ d) :
      TopChannel (unitScale S.V) (unitScale (D.aux S hS ht)) D.ξ
        (reps a s ha) (rows a s).U := by
    rw [hg a s ha]
    exact channel _ hS ha ht D
  exact ⟨PhysicalFamily.ofPaths hp (fundamental_shift hS) (hu.carries hS ht) hu.top
    rows reps hc hz,hg⟩

end Kpz.ThermalDefect.Slots.Rectangular
