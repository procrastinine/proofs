import Kpz.ThermalCorrected.ConnectedSweep
import Kpz.YangianCorrected.CellCharges

/-!
# The marked response through third order

The term linear in the charge contributes only on a single cell. The
term involving the corrected charge also has a two-cell contribution,
which is exactly the sum of the corrections crossing their common cut.
These identities apply to any observable used as the mark.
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


lemma signed_mark {B : Type*} [AddCommGroup B] [Module ℂ B]
    {f : (Fin n → Bool) → ℂ} {Z : (Fin n → Bool) → B} {Y : B}
    (g : B →ₗ[ℂ] ℂ) {v w : ℂ} {e : ℝ}
    (hz : ∑ i, coefficient n i • Z i = Y)
    (he : ∀ i, ‖f i - v - w*g (Z i)‖ ≤ e) :
    ‖(∑ i, coefficient n i • f i) - (if n = 0 then v else 0) - w*g Y‖ ≤ 2^n * e := by
  rw [← signed_constant,← hz,map_sum,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  simp_rw [map_zsmul,mul_smul_comm,← smul_sub]
  exact signed_bound he

theorem connected_mark (U : F.Intervals t L K p s) (hb : Disc (budget L K) b)
    (h : F.Tested t r) (hw : F.Windows t L K) (hs : 0 < s) (hp : 2 ≤ p)
    (hr : r ≤ d+1) (hL : d+1 ≤ L)
    (hu : |u| ≤ 1/2) (hl : l+d ≤ k) (ht : ∀ j ∈ c, d ≤ j)
    (hP : 0 ≤ P) (hn : ntr P = 1) (hQ : ∀ i, Commute P (Q F.S l (k+c.sum) i))
    {a : ℝ} (ha : 0 < a) (hab : a ≤ b/2) (hz : |u| < a) (J : Mat α) :
    let M := traceBudget L K a (k+c.sum-l)
    let Y := Q F.S l (k+c.sum)
    let Z := F.charge t l k c
    ‖symTest P J (trLL (connected U hu d l k c)) -
        (if c.length = 0 then prefactor s u * symTest P J (Y 2) else 0) -
        (u:ℂ)^3*(8*((s:ℂ)*(s+2)/12)/(s:ℂ)^3)*symTest P J (Z 2)‖ ≤
      2^c.length * (‖J‖ * (2*(M/s)*(|u|/a)^4)) := by
  dsimp only
  have hz' : ‖(u:ℂ)‖ < a := by simpa
  rw [connected_expand U hb hu (by linarith) hl ht,map_sum,map_sum]
  simp_rw [map_zsmul]
  have hc := congrFun (Family.charge_sum h hr hl ht) 2
  simp only [Finset.sum_apply,Pi.smul_apply] at hc
  refine signed_mark (symTest P J) hc ?_
  intro i
  obtain ⟨_,_,_,hJ⟩ := short_measurement U hb h hw hs hp (memory d k c i)
    (fun j => (Nat.add_le_add_right (memory_le ..) _).trans hL)
    (show l ≤ k+c.sum by omega) hP hn hQ ha hab hz'
  simpa using! hJ J

end Kpz.ThermalTransport.FiniteRow.SpinMoment

