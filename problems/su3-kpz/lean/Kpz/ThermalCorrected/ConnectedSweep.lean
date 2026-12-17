import Kpz.ThermalCorrected.TransferScalar
import Kpz.YangianCorrected.MemoryAction
import Kpz.YangianCorrected.JoinEstimate
import Kpz.YangianCorrected.PairControl

/-!
# The response of a connected collection of cells

Alternating over the boundary conditions gives the exact difference
operator. We use this identity for short collections and a direct
unitary norm estimate for long ones.
-/

noncomputable section
namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Matrix Complex PowerSeries
open scoped Kronecker Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι α : Type} [Fintype α] [DecidableEq α]
    {F : Cartesian.Family ι (Mat α)} {t : Finset ι} {r m l n s p L : ℕ}
open Cartesian Conjugation

open Kpz.Yangian.Corrected.Symmetric.Rotation
open Metric Ring
variable [Nonempty α] {K b : ℝ} {z : ℂ}


open Kpz.CurrentBound Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder

variable {P : Mat α}

open CellWord Window
variable {d k : ℕ} {c : List ℕ} {u : ℝ}


lemma masked_sweep (U : F.Intervals t L K p s) (hb : Disc (budget L K) b)
    (hu : |u| ≤ 1/2) (hz : ‖(u:ℂ)‖ < b) (o : ℕ → ℕ) (hl : l ≤ n) :
    U.sweepAt hb hz o l n =
      Unitary.toUnits (product (masked (U.realRows hu) o l) l n) := by
  induction n,hl using Nat.le_induction with
  | base => rw [U.sweep_empty,product_empty _ le_rfl,map_one]
  | succ n hl ih =>
    rw [U.sweep_step hb hz o hl,product_step _ hl,ih,masked,Window.truncate,quotient,
      map_mul,map_mul,map_inv,← mul_assoc,U.unit_real hb hu hz,U.unit_real hb hu hz]

omit [Nonempty α] in
def connected (U : F.Intervals t L K p s) (hu : |u| ≤ 1/2) (d l k : ℕ) (c : List ℕ) :=
  component (Window.truncate (U.realRows hu) d) d l k c (axis (spin s) α)

theorem connected_expand (U : F.Intervals t L K p s) (hb : Disc (budget L K) b)
    (hu : |u| ≤ 1/2) (hz : ‖(u:ℂ)‖ < b) (hl : l+d ≤ k) (ht : ∀ j ∈ c, d ≤ j) :
    connected U hu d l k c = ∑ i, coefficient c.length i •
      sweepResponse U (memory d k c i) l (k+c.sum) u := by
  rw [connected,component_expand _ hl ht]
  apply Finset.sum_congr rfl
  intro i _
  have he : l ≤ k+c.sum := by omega
  rw [sweep_value U hb hz _ he,masked_sweep U hb hu hz _ he]
  rfl

theorem connected_bound [DecidableEq ι] (U : F.Intervals t L K p s)
    (h : F.Tested t r) (hw : F.Windows t L K) (hR : Ready L K b p s)
    (hs : 4 ≤ s) (hp : 0 < p) (hd : 0 < d) (hl : 2*p*r ≤ d) (hL : 2*d+1 ≤ L)
    (hu : |u| ≤ 1/2) (ha : |u| ≤ b/2) (hk : d ≤ k)
    (ht : ∀ j ∈ c, d ≤ j) (l : ℕ) :
    ‖connected U hu d l k c‖ ≤
      (2 * (Family.joinCost L p d K / s))^c.length * ‖spin s 2‖ := by
  rw [connected,component_norm]
  refine (U.linked_bound h hw hR hs hp hd hl hL hu ha hk c ht _).trans ?_
  exact mul_le_mul_of_nonneg_left (Pair.norm_aux (spin s 2)) (pow_nonneg
    (mul_nonneg (by norm_num) (div_nonneg (Family.joinCost_nonneg ..) (by positivity))) _)

end Kpz.ThermalTransport.FiniteRow.SpinMoment


