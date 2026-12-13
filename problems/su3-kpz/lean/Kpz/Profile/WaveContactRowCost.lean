import Kpz.Profile.WaveContactDistance
import Kpz.Profile.ScatterGaugeSeparate

/-!
# Comparing two cuts in the rectangular model

The finite charge displacement is the distance of the two boundary
vectors, even when the two rectangles have different heights. The
same argument applies to the three real changes of a rectangle.
-/

noncomputable section

open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows.Gate
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.Cut.Contact

open Scatter RectangleModule

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] {d : ℕ} [NeZero d]
    {a b s t : ℕ} {q : Matrix (Fin d) (Fin d) ℂ} {u v : ℝ}


open Kpz.LaxFamily Kpz.Rows Kpz.Setting

variable {n : ℕ} (L : Kpz.LaxFamily.Setting n d) (hL : IsDefiningSU L)

theorem mixed_cut_exact (R : RectangleModule ι d a s) (S : RectangleModule κ d b t)
    (ha₀ : 1 ≤ a) (ha : a < d) (hb₀ : 1 ≤ b) (hb : b < d)
    (hh : q.IsHermitian) (ht : trace q = 0) {U : unitaryGroup (ι × κ) ℂ}
    (he : (R.evaluation ha.le).Exchanges (S.evaluation hb.le) u v U) :
    ‖Innovation.cut R L hL ha₀ ha q u - Innovation.cut S L hL hb₀ hb q v‖ =
      normalizedHS (U.valᴴ * auxHom ι κ (R.action q) * U.val - siteHom ι κ (S.action q)) := by
  have hu : U.valᴴ * U.val = 1 := UnitaryGroup.star_mul_self U
  apply norm_cut_of_overlap hu (R.action_herm hh) (cut_norm L hL R ha₀ ha hh ht u)
    (cut_norm L hL S hb₀ hb hh ht v)
  rw [changes_pair hL R S ha₀ ha hb₀ hb hh ht he]
  symm
  exact overlap_square hu (by rw [conjTranspose_auxHom,R.action_herm hh])
    (by rw [conjTranspose_siteHom,S.action_herm hh]) (mixed_zero (R.trace_action_zero ha.le ht) _)
    (transport_total_mixed R S ha.le hb.le he ht)

theorem width_change (R : RectangleModule ι d a s) (S : RectangleModule κ d a t)
    (ha₀ : 1 ≤ a) (ha : a < d) (hs : d ≤ s) (ht : s ≤ t) (ht' : t ≤ s+1)
    (hh : q.IsHermitian) (htr : trace q = 0) (hq : trace (qᴴ*q) = d) (u v : ℝ) :
    ‖Innovation.cut R L hL ha₀ ha q u - Innovation.cut S L hL ha₀ ha q v‖^2 ≤
      1600*d*Real.log (2*s) * ((t:ℝ)-s+|u-v|)^2 := by
  obtain ⟨U,he⟩ := (R.evaluation ha.le).exists_exchange (S.evaluation ha.le) u v
  rw [cut_exact L hL R S ha₀ ha hh htr he]
  exact width_discrepancy R S ha₀ ha L.two_le hs ht ht' htr hq he

theorem height_change (R : RectangleModule ι d a s) (S : RectangleModule κ d (a+1) s)
    (ha₀ : 1 ≤ a) (ha : a < d) (hb : a+1 < d) (hs : d ≤ s)
    (hh : q.IsHermitian) (htr : trace q = 0) (hq : trace (qᴴ*q) = d) (u : ℝ) :
    ‖Innovation.cut R L hL ha₀ ha q u - Innovation.cut S L hL (Nat.succ_pos a) hb q u‖^2 ≤
      160*s^2/(d:ℝ) := by
  obtain ⟨U,he⟩ := (R.evaluation ha.le).exists_exchange (S.evaluation hb.le) u u
  rw [mixed_cut_exact L hL R S ha₀ ha (Nat.succ_pos _) hb hh htr he]
  exact height_discrepancy R S ha hb L.two_le hs htr hq he

end Kpz.Profile.Cut.Contact
