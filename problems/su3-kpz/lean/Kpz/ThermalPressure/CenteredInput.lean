import Kpz.ThermalDefect.ResponseBlocks
import Kpz.ThermalDefect.SiteLaw

/-!
# Taking the centred jet before the physical response
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.Operator ContDiff Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.Profile.Cut.Jet
variable {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows} {U : ℂ → Term α d} {w : ℂ}

variable {F : ℝ → Term α d}

def centredJet (m : ℕ) (F : ℝ → Term α d) : Fin m → Term α d :=
  fun j => centred (ThermalDefect.inputs m F j)

theorem centred_response (Q : RationalSquare V) (hf : Smooth F)
    (hc : width c ≤ m) :
    centred (response Q m F c) = registerMap α Q m c (centredJet m F) := by
  let a := fun t => ntr (F t)
  have ha : ContDiff ℝ ∞ a := (meanMap (α × Fin d)).contDiff.comp hf
  have he : centredJet m F = ThermalDefect.inputs m F -
      ThermalDefect.inputs m (scalarInput α d a) := by
    funext j
    change _ - _ = _ - iteratedDeriv j.val (fun t => a t • (1 : Term α d)) 0
    rw [iteratedDeriv_smul_const (ha.of_le
      (WithTop.coe_le_coe.mpr (show (j.val:ℕ∞) ≤ ⊤ from le_top))).contDiffAt,
      show iteratedDeriv j.val a 0 = ntr (ThermalDefect.inputs m F j) from
        jet_map (meanMap (α × Fin d)) hf _ _]
  have hm : ntr (response Q m F c) = shiftMean c a := by
    rw [response_trace Q hf hc,shiftMean]
    exact Finset.sum_congr rfl fun _ _ => Complex.real_smul
  rw [he,map_sub,registerMap_inputs Q hf hc,registerMap_inputs Q (scalar_smooth _ _ ha) hc,
    scalar_response _ Q ha hc,centred,hm]

def fieldJet (m : ℕ) (U : ℂ → Term α d) (w : ℂ) :=
  centredJet m (ThermalDefect.field U w)

omit [NeZero d] [NeZero m] [Nonempty α] in
lemma fieldJet_eq (hu : Holomorphic U) (hw : Strip.inside w) (j : Fin m) :
    fieldJet m U w j =
    centred ((-1:ℂ)^j.val • iteratedDeriv j.val (tangent U) w) := by
  rw [fieldJet,centredJet,ThermalDefect.inputs,ThermalDefect.field,displaced_jet (hu.rate hw)]

theorem centred_entrance (Q : RationalSquare V) (hu : Holomorphic U)
    (hc : width c ≤ m) (hw : Strip.inside w) :
    centred (entrance Q m U c w) = registerMap α Q m c (fieldJet m U w) :=
  centred_response Q (hu.jet.smooth _ hw) hc

end Kpz.ThermalPressure
