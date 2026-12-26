import Kpz.Ballistic.RectanglePeak
import Kpz.Ballistic.BlockAverages

/-!
# From the field maximum to the expected spin

Differences of central eigenvalues are bounded by a fixed multiple
of the loss in field value. Averaging this estimate with the Gibbs
probabilities bounds the error in every central component, uniformly
over rectangles of all widths.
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

open Kpz.Profile.Scatter.Sectors

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a s : ℕ} (R : RectangleModule ι d a s)
    {l : Fin d → ℝ}

open Kpz.ThermalCurrent.Reduction Gaps

variable {J : Type} [Fintype J] {H K : Mat ι} (Q : Resolution (two H K) J)

lemma expectation_bound [Nonempty ι] {C : ℝ} (hC : 0 < C) (i : J)
    (hi : ∀ j, Q.value j false ≤ Q.value i false)
    (hs : ∀ j, |Q.value j true - Q.value i true| ≤ C * (Q.value i false - Q.value j false)) :
    |(gibbs (-H) 1 K).re - Q.value i true| ≤ C * Gaps.error (Fintype.card ι) := by
  calc
    _ = |∑ j, (Q.value j true - Q.value i true) * prob Q j| := by
      rw [prob_eval (X:=K) Q (fun j => Q.value j true) (fun j => Q.eigen j true)]
      simp only [sub_mul,sum_sub_distrib,← mul_sum,prob_total Q,mul_one]
    _ ≤ ∑ j, |(Q.value j true - Q.value i true) * prob Q j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, C * (Q.value i false - Q.value j false) * prob Q j := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul,abs_of_pos (prob_pos Q j)]
      exact mul_le_mul_of_nonneg_right (hs j) (prob_pos Q j).le
    _ = C * (Q.value i false - (gibbs (-H) 1 H).re) := by
      rw [prob_eval (X:=H) Q (fun j => Q.value j false) (fun j => Q.eigen j false)]
      simp only [mul_assoc,← mul_sum,sub_mul,sum_sub_distrib,prob_total Q,mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (near_top Q i hi) hC.le

variable {F : Frame d} {m : ℕ} [NeZero d] [NeZero m]
    (D : RectangleModule (Fin m) d a s) (ha : a ≤ d) (hS : IsDefiningSU S)

def row : Rep (algebra S) (Fin m) := unitScale (D.aux S hS ha)

lemma row_action (v : Fin n → ℝ) :
    (row D ha hS).act v = D.action ((unitScale S.V).act v) := by
  simp only [row,unitScale,LaxFamily.Rep.scale,LaxFamily.Rep.act,D.aux_T S hS ha,
    map_sum,map_smul]

theorem row_bound (hp : F.Adapted S p) (hq : q ∈ Drude.center (algebra S) p)
    {C : ℝ} (hC : 0 < C) (hs : Splits (algebra S) p q C) :
    |(gibbs (-(row D ha hS).act p) 1 ((row D ha hS).act q)).re -
      s * initial a (entries (F.read S q))| ≤ C * Gaps.error m := by
  let T := row D ha hS
  obtain ⟨J,_,⟨Q⟩⟩ := resolve_two (T.act_herm p) (T.act_herm q)
    (Kpz.ThermalOrder.Boundary.commute_of_bracket
      (mem_centralizer.mp (Drude.center_le (algebra S) p hq))).symm
  obtain ⟨U,hU⟩ := D.lift_exists F.u
  have he (v : Fin n → ℝ) : T.act v = rotate U.val (D.action (F.read S v)) := by
    rw [← hU,F.rotate_read,row_action]
  have hm := he p
  have hn := he q
  rw [show F.read S p = _ from hp] at hm
  conv_rhs at hn => rw [(central_form hS hp hq).1]
  obtain ⟨i,hi,hit⟩ := peak D Q F _ U hm hn
  rw [← hit]
  simpa only [Fintype.card_fin] using expectation_bound Q hC i hi (deficit Q hs i hi)

end Colours

end Kpz.Ballistic
