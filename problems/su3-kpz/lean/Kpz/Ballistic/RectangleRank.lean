import Kpz.Ballistic.RectangleDetect
import Kpz.YangianEnergy.OpenCut

/-!
# Ballistic rank and block averages for rectangular spins

For any rectangular physical site, the current form has range equal
to the center of the field centralizer. Thus its rank is one less
than the number of distinct eigenvalues in the defining space. A Lie
direction has positive weight exactly when at least two field blocks
have different averages. These statements include the zero field.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

open Kpz.Yangian Kpz.Profile Kpz.Profile.Scatter Kpz.ThermalOrder
open Kpz.ThermalDefect.Slots.Rectangular

namespace Colours

variable {d n : ℕ} {S : Kpz.LaxFamily.Setting n d} {p q : Fin n → ℝ}

variable {F : Frame d} [NeZero d]

open Kpz.ThermalDefect Kpz.ThermalState.Fusion Kpz.Profile.Cut

variable {k b t : ℕ} [NeZero k] {η : Bond k} {L : Two k} {σ : ℝ} {y : Fin n → ℝ}
    (D : RectangleModule (Fin k) d b t) (hb : b ≤ d) (hS : IsDefiningSU S)

theorem range_eq (he : η.h = toCfg L) (hi : Invariant (row D hb hS) L)
    (hy : y ≠ 0) (ht : Yangian.Test (row D hb hS) L σ ((row D hb hS).act y)) (hσ : σ ≠ 0)
    (hD : 0 < (row D hb hS).cT) (p : Fin n → ℝ) (β : ℝ) :
    LinearMap.range (Drude.operator (Drude.spin (act_admissible he hi p) β (row D hb hS))) =
      Drude.center (algebra S) p := by
  obtain ⟨F,hp⟩ := exists_frame S p
  exact Drude.full (Drude.range_le he hi hy ht p β)
    (fun _ hq hne => central_positive D hb hS he hi hy ht hσ hD hp hq hne β)

theorem rank_formula (he : η.h = toCfg L) (hi : Invariant (row D hb hS) L)
    (hy : y ≠ 0) (ht : Yangian.Test (row D hb hS) L σ ((row D hb hS).act y)) (hσ : σ ≠ 0)
    (hD : 0 < (row D hb hS).cT) (hp : F.Adapted S p) (β : ℝ) :
    let Q := Drude.spin (act_admissible he hi p) β (row D hb hS)
    Drude.rank Q + 1 = Fintype.card F.Blocks ∧
      ∀ v, 0 < Q v ↔ ∃ a b, F.average S v a ≠ F.average S v b := by
  have hr := range_eq D hb hS he hi hy ht hσ hD p β
  refine ⟨?_,fun v => ?_⟩
  · rw [Drude.rank,hr,center_dimension hS hp]
  rw [Drude.positive_iff_pair (Drude.spin_nonnegative _ _ _) hr,block_criterion hS hp]

open Kpz.Yangian.Periodic

/-- The rational interaction on any nontrivial rectangle, at arbitrary nonzero
coupling, scalar shift, real inverse temperature and field. -/
theorem rectangular_rank {site : RowIndex d}
    (B : RectangleModule (Fin k) d (site.1.val + 1) (site.2 + 1))
    (hσ : σ ≠ 0) (μ β : ℝ) (hp : F.Adapted S p) :
    let Q := Slots.Rectangular.square B hS (rank_bound site)
    let η := openBond (Q.interaction_herm σ μ)
    let G := Drude.spin (act_admissible (η:=η) rfl (Q.interaction_invariant σ μ) p) β
      (Slots.Rectangular.spin hS B)
    Drude.rank G + 1 = Fintype.card F.Blocks ∧
      ∀ v, 0 < G v ↔ ∃ a b, F.average S v a ≠ F.average S v b := by
  let Q := Slots.Rectangular.square B hS (rank_bound site)
  let i : Fin n := ⟨0,spin_count hS⟩
  have hy : (Pi.single i 1 : Fin n → ℝ) ≠ 0 := fun h => by simpa using congrFun h i
  exact rank_formula B (rank_bound site) hS (η:=openBond (Q.interaction_herm σ μ))
    rfl (Q.interaction_invariant σ μ) hy (Q.interaction_test σ μ _) hσ
    (spin_positive hS B) hp β

end Colours

end Kpz.Ballistic
