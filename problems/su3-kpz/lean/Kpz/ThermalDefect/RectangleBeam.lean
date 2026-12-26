import Kpz.ThermalDefect.RectangleMean
import Kpz.ThermalDefect.SiteLaw

/-!
For a fused pair of identical registers the two spectral shifts are
opposite. The scalar logarithmic derivative common to both branches
can be discarded. Its difference from the vertical normalization gives
an explicit source on the row with the physical height.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.Operator ContDiff Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

variable {d n : ℕ} [NeZero d] {ι κ μ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
  {X : Term ι d} {Y : Term κ d} {Z : Term μ d}

open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy
variable {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows}

variable {F : ℝ → Term ι d} {H : ℝ → Term κ d}

open Kpz.Profile.Cut.Jet


open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell Kpz.Profile.Scatter
open Kpz.ThermalState.Fusion
variable {k a s b : ℕ} [NeZero k] {site i : RowIndex k}
namespace Slots


namespace PhysicalFamily

variable (D : PhysicalFamily Q site) {T : AtomTable}


def productBeam (A B : SpectralRow Q) (u : ℝ) :=
  (A.realBeam u).follow B u (real_inside u)

def horizontalBeam (i : RowIndex k) (u : ℝ) :=
  productBeam (D.row (i.1.val+1) (i.2+2)) (D.row (i.1.val+1) i.2) u

def verticalBeam (i : RowIndex k) (u : ℝ) :=
  (productBeam (D.row (i.1.val+2) (i.2+1)) (D.row i.1.val (i.2+1)) u).offset
    (offset (site.1.val+1) (site.2+1) i.1.val i.2 u) (offset_smooth _ _ _ _ u)

variable {D}

private lemma fixed {P : ℂ → Mat ι} {w a : ℂ} {t : ℝ} {W : Mat ι}
    (h : LogAt P (w-t) W a) {f : ℝ → Mat ι} (he : f t = W) :
    HasRateAt (displaced P w) f a t :=
  h.rate (by rw [sub_self,zero_smul,add_zero,he])

private lemma offset_mean (M : Beam d) (a : ℝ → ℂ) (ha : ContDiff ℝ ∞ a) (t : ℝ) :
    phaseMean (M.offset a ha) t = phaseMean M t + a t := by
  have calcMean {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
      (X : Matrix I I ℂ) (c : ℂ) : ntr (X + c • 1) = ntr X + c := by
    rw [ntr_add,ntr_smul,ntr_one,mul_one]
  exact calcMean (M.F t) (a t)

omit [NeZero d] [NeZero k] in
/-- Away from the origin of the slots, the three products of gates have the same logarithmic
rate, with the entering terms of the edge pair and of its two parts. -/
theorem spectrum.rates (h : D.spectrum T) (i : RowIndex k) (u : ℝ) {t : ℝ} (ht : t ≠ u) :
    ∃ a, HasRateAt (displaced (D.same i) u) ((D.rows i).edge u).F a t ∧
      HasRateAt (displaced (D.verticalPair i) u) (D.verticalBeam i u).F a t ∧
      HasRateAt (displaced (D.horizontalPair i) u) (D.horizontalBeam i u).F a t := by
  have hz : ((u:ℂ)-t).re ≠ 0 := by simpa using (sub_ne_zero.mpr (Ne.symm ht))
  refine ⟨logs site (i.1.val+1) (i.2+2) (u-t) + logs site (i.1.val+1) i.2 (u-t), ?_,?_,?_⟩
  · have he := h.same_log i hz
    unfold logs at he
    rw [slotLog_shift _ _ _ _ hz,add_comm (slotLog _ i.2 _ _ _),
      show (u:ℂ)-t+tip = (u:ℂ)+tip-t by ring,
      show (u:ℂ)-t-tip = (u:ℂ)-tip-t by ring] at he
    exact fixed he rfl
  · apply (h.vertical_log i hz).rate
    unfold logs
    rw [scalar_difference _ _ _ _ hz]
    rfl
  · exact fixed (h.horizontal_log i hz) rfl

omit [NeZero d] in
theorem spectrum.beam (h : D.spectrum T) (i : RowIndex k) (u : ℝ) :
    Beam.TraceDecomposition ((D.rows i).edge u) (D.verticalBeam i u) (D.horizontalBeam i u)
      (Fusion.base i) :=
  TraceSplit.logarithmic (u:=u) (TraceSplit.displaced (D.decomposition i) u)
    fun _ ht => h.rates i u ht

omit [NeZero k] in
lemma spectrum.product_mean (h : D.spectrum T) (a s c r : ℕ) (u t : ℝ) :
    Complex.I * ntr ((productBeam (D.row a s) (D.row c r) u).F t) =
      tableMeans T a s (u-t) + tableMeans T c r (u-t) := by
  have hz : RegularPoint ((u:ℂ)-t) := .inr (shift_inside (real_inside u) t)
  change Complex.I * ntr (pairValue _ _ ((u:ℂ)-t) ((u:ℂ)-t)) = _
  rw [pairValue,incoming_mean ((h c r).regular hz).1,mul_add,
    (h a s).mean hz,(h c r).mean hz]
  rfl

omit [NeZero k] in
lemma spectrum.source (h : D.spectrum T) (i : RowIndex k) (u : ℝ) :
    IsSource (D.horizontalBeam i u) (D.verticalBeam i u) u
      (siteSource site T (fun _ _ => 0) i) := by
  have ht := StripReal.difference (d:=k) h.table.regular i
  refine ⟨?_,?_,?_⟩
  · rw [show siteSource site T (fun _ _ => 0) i = _ from
      funext (source_expression site T (fun _ _ => 0) i)]
    exact (ht.analytic u (real_inside u)).add (residue_analytic _ _ _ _ _ (by simp))
  · intro v
    rw [source_expression,Complex.add_im,ht.real,residue_real,add_zero]
  · refine Eventually.of_forall fun t => ?_
    unfold difference horizontalBeam verticalBeam
    rw [offset_mean,displaced,source_expression]
    unfold phaseMean
    rw [mul_sub,mul_add,h.product_mean,h.product_mean,offset,← mul_assoc,
      Complex.I_mul_I]
    unfold fromMeans boundaryDifference
    ring

end PhysicalFamily
end Slots
end Kpz.ThermalDefect
