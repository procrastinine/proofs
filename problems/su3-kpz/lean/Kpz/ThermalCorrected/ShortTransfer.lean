import Kpz.ThermalCorrected.ResponseTaylor

/-!
# Response of an interval with an arbitrary set of retained corrections

The same even scalar term accounts for every pattern of closed edges.
The cubic term uses the corrected charge of the retained interactions.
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

theorem short_transfer (U : F.Intervals t L K p s) (hb : Disc (budget L K) b)
    (h : F.Tested t r) (hw : F.Windows t L K) (hs : 0 < s) (hp : 2 ≤ p)
    (o : ℕ → ℕ) (ho : ∀ j, o j+1 ≤ L) (hl : l ≤ n)
    (hP : 0 ≤ P) (hn : ntr P = 1) (hQ : ∀ i, Commute P (Q F.S l n i))
    {a : ℝ} (ha : 0 < a) (hab : a ≤ b/2) (hz : ‖z‖ < a) :
    let M := traceBudget L K a (n-l)/s
    let Y := Q F.S l n
    let Z := F.corrected (F.retained t o) l n
    ‖physicalLoss P U o l n z - z^2 • transferCoeff P Y s‖ ≤ 2*M*(‖z‖/a)^3 ∧
    ‖tracedLoss U o l n z - z^3 • currentCoeff Z s‖ ≤ 2*M*(‖z‖/a)^4 := by
  obtain ⟨h₁,h₂⟩ := loss_taylor U hb h hs hp o ho hl hn hQ
  have hh (x : ℂ) (hx : ‖x‖ < a) :=
    loss_bound U hb h hw hs (by omega) o ho hl hP hn hQ hab hx
  have hle : a ≤ b := by linarith
  refine ⟨first_remainder (n:=1) ha
    ((physical_diff U hb P o hl).mono (ball_subset_ball hle))
    (loss_zero (by norm_num : 0 < 2) h₁) (fun x hx => (hh x hx).1) h₁ hz,
    first_remainder (n:=2) ha
      ((traced_diff U hb hs o hl).mono (ball_subset_ball hle))
      (loss_zero (by norm_num : 0 < 3) h₂) (fun x hx => (hh x hx).2) h₂ hz⟩

end Kpz.ThermalTransport.FiniteRow.SpinMoment

