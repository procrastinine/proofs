import Kpz.ThermalPressure.Vanishing
import Kpz.ThermalPressure.CenteredInput
import Kpz.ThermalDefect.ResponseBound

/-!
# The leading tensor of a physical hierarchy on a cell
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalState.Fusion
open Kpz.ThermalHierarchy Kpz.Profile.Cut.Jet
variable {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows} {U : ℂ → Term α d} {w : ℂ}
variable {k : ℕ} {i : RowIndex k} {L : Line Q m} {D : ℝ}

def colour (V : Rep G (Fin d)) (a : Fin N) := (-Complex.I) • V.T a

def endSpin (Q : RationalSquare V) (m : ℕ) [NeZero m] (c : Flows) (a : Fin N) :=
  firstMap Q m c (colour V a)

def headJet (m : ℕ) [NeZero m] (i : RowIndex k) (w : ℂ)
    (T : Fin N → Mat α) (V : Rep G (Fin d)) :=
  atEntrance m (principal i w T (colour V))

structure JetBound (m : ℕ) [NeZero m] (i : RowIndex k) (w : ℂ)
    (T : Fin N → Mat α) (V : Rep G (Fin d)) (X : Fin m → Term α d) (D : ℝ) : Prop where
  centered : ∀ j, ptrA (X j) = 0
  traceless : ∀ j, ptrA (headJet m i w T V j) = 0
  main : ‖headJet m i w T V‖ ≤ D * magnitude i w
  error : ‖X - headJet m i w T V‖ ≤ D * ((scale i w)⁻¹ * magnitude i w)

abbrev Near (m : ℕ) [NeZero m] (i : RowIndex k) (w : ℂ)
    (T : Fin N → Mat α) (V : Rep G (Fin d)) (U : ℂ → Term α d) (D : ℝ) :=
  JetBound m i w T V (fieldJet m U w) D

variable {T : Fin N → Mat α}

omit [Nonempty α] in
lemma register_principal (Q : RationalSquare V) (hc : Periodic.width c ≤ m)
    (i : RowIndex k) (w : ℂ) (T : Fin N → Mat α) :
    registerMap α Q m c (headJet m i w T V) = principal i w T (endSpin Q m c) := by
  let E := (LinearMap.single ℂ (fun _ : Fin m => Term α d) 0)
  have he : headJet m i w T V = E (principal i w T (colour V)) := rfl
  rw [he,principal,principal,coupled,coupled,map_smul,map_sum,map_smul,map_sum]
  exact congrArg (_ • ·) (Finset.sum_congr rfl fun a _ => registerMap_first Q hc _ _)

omit [NeZero d] [Nonempty α] [Fintype α] [DecidableEq α] in
lemma principal_offset (i : RowIndex k) (w : ℂ) (T : Fin N → Mat α)
    (A B : Fin N → One d) (t : ℝ) :
    principal i w T (offset A B t) =
      principal i w T A + (t:ℂ) • principal i w T B := by
  simp only [principal,offset,coupled,kronecker_add,kronecker_smul,Finset.sum_add_distrib,
    ← Finset.smul_sum,smul_add,smul_comm (t:ℂ)]

def transferPair (L : Line Q m) (t : ℝ) (X : Fin m → Term α d) :=
  registerMap α Q m L.a X + (t:ℂ) • registerMap α Q m L.b X

def rateCost (L : Line Q m) (t : ℝ) :=
  1 + (Displacement.chargeCost Q m L.a +
    |t| * Displacement.chargeCost Q m L.b + Displacement.chargeCost Q m L.b)

omit [NeZero d] in
lemma rateCost_pos (L : Line Q m) (t : ℝ) : 0 < rateCost L t := by
  have hx := Displacement.chargeCost_nonneg (Q:=Q) (m:=m) L.a
  have hy := Displacement.chargeCost_nonneg (Q:=Q) (m:=m) L.b
  unfold rateCost
  positivity

lemma rate_bound (L : Line Q m) (t : ℝ) (X : Fin m → Term α d) :
    ‖transferPair L t X‖ + ‖registerMap α Q m L.b X‖ ≤ rateCost L t * ‖X‖ := by
  have ha := registerMap_bound Q (Nat.le_of_succ_le L.base) X
  have hb := registerMap_bound Q (Nat.le_of_succ_le L.direction) X
  unfold transferPair
  apply (add_le_add (norm_add_le _ _) hb).trans
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  have hc := mul_le_mul_of_nonneg_left hb (abs_nonneg t)
  unfold rateCost
  linarith [norm_nonneg X]

end Kpz.ThermalPressure
