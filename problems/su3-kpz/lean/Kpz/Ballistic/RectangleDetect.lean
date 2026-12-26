import Kpz.Ballistic.RectangleLimit
import Kpz.Ballistic.CentralResponse

/-!
# Detecting every nonzero central direction

In a traceless diagonal matrix at least one proper initial sum must
be nonzero unless the whole matrix vanishes. Applied to the central
response vector this selects the height of a detecting rectangle.
The exchange with the physical site exists for this height at every
width.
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

omit [NeZero d] in
lemma initial_step (l : Fin d → ℝ) (i : Fin d) :
    initial (i.val + 1) l = initial i.val l + l i := by
  have h (j : Fin d) : (if j.val < i.val + 1 then l j else 0) =
      (if j.val < i.val then l j else 0) + if j = i then l j else 0 := by
    by_cases he : j = i
    · simp [he]
    have hn : j.val ≠ i.val := fun h => he (Fin.ext h)
    simp only [ite_eq_right he,add_zero,show j.val < i.val + 1 ↔ j.val < i.val by omega]
  simp only [initial,h,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

include hS in
theorem initial_nonzero (hp : F.Adapted S p)
    (hq : q ∈ Drude.center (algebra S) p) (hne : q ≠ 0) :
    ∃ a : ℕ, 0 < a ∧ a < d ∧ initial a (entries (F.read S q)) ≠ 0 := by
  by_contra! hn
  let l := entries (F.read S q)
  have hz (a : ℕ) (ha : a ≤ d) : initial a l = 0 := by
    rcases ha.eq_or_lt with he|hlt
    · subst a
      simp only [initial,Fin.isLt,ite_true,l,sum_entries,F.traceless,Complex.zero_re]
    rcases a.eq_zero_or_pos with he|hpos
    · simp [he,initial]
    exact hn a hpos hlt
  have hl : l = 0 := by
    funext i
    have hh := initial_step l i
    rw [hz _ i.isLt,hz _ i.isLt.le,zero_add] at hh
    exact hh.symm
  apply hne
  apply F.injective S
  rw [(central_form hS hp hq).1,show entries _ = _ from hl]
  simp [diagR,Frame.read,Rep.act_zero]

theorem central_positive (he : η.h = toCfg L) (hi : Invariant (row D hb hS) L)
    (hy : y ≠ 0) (ht : Yangian.Test (row D hb hS) L σ ((row D hb hS).act y)) (hσ : σ ≠ 0)
    (hD : 0 < (row D hb hS).cT) (hp : F.Adapted S p)
    (hq : q ∈ Drude.center (algebra S) p) (hne : q ≠ 0) (β : ℝ) :
    0 < Drude.spin (act_admissible he hi p) β (row D hb hS) q := by
  have hv : (row D hb hS).act q ≠ 0 := fun hz => hne (act_injective hD.ne' hz)
  obtain ⟨z,hz,hnz,hr⟩ := Gaps.response_vector he hi hy ht hσ hq hv β
  obtain ⟨a,ha,had,hn⟩ := initial_nonzero hS hp hz hnz
  let m (s : ℕ) := Module.finrank ℂ (exteriorPower had.le s).hilbert
  let B (s : ℕ) : RectangleModule (Fin (m s)) d a s := exteriorRectangle had.le s
  let (s : ℕ) : NeZero (m s) :=
    ⟨Fin.pos_iff_nonempty.mpr (Primitive.nonempty_index (exteriorPower had.le s)) |>.ne'⟩
  obtain ⟨_,_,_,_,_,r,_,_,hdim,_⟩ := row_absorption hS D hb hD ha had
  have hm : ∃ r : ℕ, ∀ᶠ s in atTop, m s ≤ (s+1)^r := by
    refine ⟨r,?_⟩
    filter_upwards [hdim] with s hs
    rw [← Fintype.card_fin (m s)]
    exact hs
  obtain ⟨w,hw,hlim,hw'⟩ := rectangle_limit B had.le hS hp hm
  refine Gaps.detect (fun s => row (B s) had.le hS) he hi hy ht hσ hq hv hw hm
    (.of_forall fun s => ⟨_,_,_,_,_,(data (B s) D hS had.le hb).phases (root (B s) D)⟩)
    hlim ?_
  rwa [← hr w hw,hw' z hz]

end Colours

end Kpz.Ballistic
