import Kpz.ThermalDefect.PassSource

/-!
# The stacked coefficient

The auxiliary conjugation drops out of the Taylor coefficients.
Only the action of the second row on the physical sites remains.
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


variable {R : Gate κ d} {K : ℝ → Term κ d}

def firstTerm (κ : Type) [Fintype κ] [DecidableEq κ] (Q : RationalSquare V)
    (m : ℕ) [NeZero m] (F : ℝ → Term ι d) (t : ℝ) :=
  eA2 (Fin d) (eA2 κ (Probe.endpoint Q m F t))

omit [NeZero d] in
lemma firstTerm_smooth (κ : Type) [Fintype κ] [DecidableEq κ] (Q : RationalSquare V)
    (m : ℕ) [NeZero m] (hf : Smooth F) : Smooth (firstTerm κ Q m F) :=
  smooth_linear ((eA2 _).toLinearMap.restrictScalars ℝ)
    (smooth_linear ((eA2 _).toLinearMap.restrictScalars ℝ) (Probe.smooth_endpoint Q hf))

lemma firstTerm_same (κ : Type) [Fintype κ] [DecidableEq κ] (Q : RationalSquare V)
    (m : ℕ) [NeZero m] (hf : Smooth F) :
    Same (m-1) (Probe.moved Q (0:Fin m) m (fun u => gA κ (F u))) (firstTerm κ Q m F) := by
  intro n hn
  have hp := NeZero.pos m
  have hx : n < m := by omega
  have hs : Smooth (fun u => gA κ (F u)) := smooth_linear ((gA κ).toLinearMap.restrictScalars ℝ) hf
  rw [moved_eq Q hs hx, coeff_left κ Q hf hx]
  let L := ((eA2 (Fin d)).comp (eA2 κ (d:=d) (r:=m) (α:=ι))).toLinearMap
  exact (iterated_linear (L.restrictScalars ℝ) (Probe.smooth_endpoint Q hf) n 0).symm

lemma erased (h : Intertwines Q R K) (m : ℕ) [NeZero m] (hf : Smooth F) :
    let X := Probe.moved Q (0:Fin m) m (fun u => gA κ (F u))
    Same (m-1) (fun t => Ad (probeInput ι K m t)ᴴ (X t)) X := by
  intro X
  have hx : Smooth X := Probe.smooth_moved Q
    (smooth_linear ((gA κ).toLinearMap.restrictScalars ℝ) hf) _ _
  have he := firstTerm_same κ Q m hf
  refine (same_Ad (smooth_star (input_smooth ι h.smooth m)) hx
    (firstTerm_smooth κ Q m hf) he).trans ((Same.of_eq ?_).trans he.symm)
  intro t
  apply Ad_fixed
  · rw [conjTranspose_conjTranspose]
    exact input_unit ι h m t
  exact (Probe.commute_adjoint (source_right (K t) (Probe.endpoint Q m F t)).symm
    (mul_eq_one_comm.mp (input_unit ι h m t))).symm

theorem coefficient_behind (h : Intertwines Q R K) (hf : Smooth F) (hn : n < m) :
    coefficient Q m (behind K F) n =
    Ad (eB2 ι (R.Ug (r:=m)))ᴴ (eA2 κ (coefficient Q m F n)) := by
  let X := Probe.moved Q (0:Fin m) m (fun u => gA κ (F u))
  have hx : Smooth X := Probe.smooth_moved Q
    (smooth_linear ((gA κ).toLinearMap.restrictScalars ℝ) hf) _ _
  apply Probe.first_injective (β := Fin d)
  rw [← moved_eq Q (behind_smooth h.smooth hf) hn, funext (move_behind h m F),
    Ad_derivative _ (smooth_Ad (smooth_star (input_smooth ι h.smooth m)) hx),
    erased h m hf n (by omega)]
  have hs : Smooth (fun u => gA κ (F u)) := smooth_linear ((gA κ).toLinearMap.restrictScalars ℝ) hf
  rw [moved_eq Q hs hn,
    coeff_left κ Q hf hn, Ad, Ad, map_mul, map_mul, eA2_conjTranspose, eA2_conjTranspose, eA2_conjTranspose]

end Kpz.ThermalDefect
