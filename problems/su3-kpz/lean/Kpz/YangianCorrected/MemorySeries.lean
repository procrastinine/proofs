import Kpz.YangianCorrected.MemorySupport
import Kpz.YangianCorrected.RotationLong
import Kpz.YangianCorrected.JetReciprocal

/-!
# Analytic and formal products for a collection of memory lengths

The order of multiplication is the same in the formal ring and in
the physical matrix algebra. The memory is allowed to restart at
any site.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected
open Axis

namespace Cartesian.Family

variable {ι α : Type} [Fintype α] [DecidableEq α]
variable {F : Family ι (Mat α)} {t : Finset ι} {m l k n L r p s : ℕ} {K : ℝ}

open Kpz.Yangian.Corrected.Symmetric
open Kpz.Yangian.Corrected.Symmetric.Rotation hiding Bounded


open PowerSeries Metric

def localSeries (F : Family ι (Mat α)) (t : Finset ι) (s m n : ℕ) :=
  if m < n then formal (F.stepSeries t m n (fun _ => 1)) s else 1

def seriesAt (F : Family ι (Mat α)) (t : Finset ι) (s : ℕ)
    (o : ℕ → ℕ) (l : ℕ) : ℕ → PowerSeries (PairM (SymIdx 2 s) α)
  | 0 => 1
  | n+1 => if l ≤ n then F.localSeries t s (max l (n-o n)) (n+1) *
      (Jet.reflected (F.localSeries t s (max l (n-o n)) n) * seriesAt F t s o l n) else 1

lemma series_empty (F : Family ι (Mat α)) (t : Finset ι) (s : ℕ) (o : ℕ → ℕ) (l : ℕ) :
    F.seriesAt t s o l l = 1 := by
  cases l <;> simp [seriesAt]

lemma series_step (F : Family ι (Mat α)) (t : Finset ι)
    (s : ℕ) (o : ℕ → ℕ) (hl : l ≤ n) :
    F.seriesAt t s o l (n+1) = F.localSeries t s (max l (n-o n)) (n+1) *
      (Jet.reflected (F.localSeries t s (max l (n-o n)) n) * F.seriesAt t s o l n) := by
  rw [seriesAt,ite_eq_left hl]

lemma Tested.reflect (h : F.Tested t r) (hs : 0 < s) (m n : ℕ) :
    Jet.reflected (F.localSeries t s m n) * F.localSeries t s m n = 1 := by
  unfold localSeries
  split
  · exact unitary_series (h.solution (by omega) _) (h.compact m n) hs
  · rw [Jet.reflected_one,mul_one]

namespace Intervals

variable (U : F.Intervals t L K p s)

def analyticSweep (o : ℕ → ℕ) (l : ℕ) : ℕ → ℂ → PairM (SymIdx 2 s) α
  | 0 => fun _ => 1
  | n+1 => if l ≤ n then fun z => U.value (max l (n-o n)) (n+1) z *
      (Ring.inverse (U.value (max l (n-o n)) n z) * analyticSweep o l n z) else fun _ => 1

lemma analytic_empty (o : ℕ → ℕ) (l : ℕ) : U.analyticSweep o l l = fun _ => 1 := by
  cases l <;> simp [analyticSweep]

lemma analytic_step (o : ℕ → ℕ) (hl : l ≤ n) :
    U.analyticSweep o l (n+1) = fun z => U.value (max l (n-o n)) (n+1) z *
      (Ring.inverse (U.value (max l (n-o n)) n z) * U.analyticSweep o l n z) := by
  rw [analyticSweep,ite_eq_left hl]

lemma interval_jet (hm : m ≤ n) (hn : n-m ≤ L) :
    Jet (Doublet.order p s) (U.value m n) (F.localSeries t s m n) := by
  unfold localSeries
  split
  · exact (U.valid m n (by omega) hn).formal
  · rw [show U.value m n = fun _ => 1 from funext (U.elsewhere _ _ (by omega))]
    exact Jet.one

variable [Nonempty α] {b : ℝ} {z : ℂ} (hb : Disc (budget L K) b)

lemma analytic_value (hz : ‖z‖ < b) (o : ℕ → ℕ) (hl : l ≤ n) :
    U.analyticSweep o l n z = (U.sweepAt hb hz o l n : PairM (SymIdx 2 s) α) := by
  induction n,hl using Nat.le_induction with
  | base => rw [U.analytic_empty,sweep_empty,Units.val_one]
  | succ n hl ih =>
    simp only [U.analytic_step o hl,U.sweep_step hb hz o hl,ih,Units.val_mul,
      ← Ring.inverse_unit,unit_value]

include hb

omit [Nonempty α] in
lemma value_diff (m n : ℕ) :
    DifferentiableOn ℂ (U.value m n) (ball 0 b) := by
  by_cases h : m < n ∧ n-m ≤ L
  · exact (U.valid m n h.1 h.2).differentiable.mono (ball_subset_ball hb.small)
  · rw [show U.value m n = fun _ => 1 from funext (U.elsewhere _ _ h)]
    exact differentiableOn_const _

lemma analytic_diff (o : ℕ → ℕ) (hl : l ≤ n) :
    DifferentiableOn ℂ (U.analyticSweep o l n) (ball 0 b) := by
  induction n,hl using Nat.le_induction with
  | base => rw [analytic_empty];exact differentiableOn_const _
  | succ n hl ih =>
    rw [analytic_step _ _ hl]
    refine (U.value_diff hb _ _).mul (((U.value_diff hb _ _).inverse ?_).mul ih)
    intro z hz
    exact U.invertible_at hb (by simpa [mem_ball] using hz) _ _

lemma analytic_jet (h : F.Tested t r) (hs : 0 < s) (o : ℕ → ℕ)
    (ho : ∀ j, o j + 1 ≤ L) (hl : l ≤ n) :
    Jet (Doublet.order p s) (U.analyticSweep o l n) (F.seriesAt t s o l n) := by
  induction n,hl using Nat.le_induction with
  | base => rw [analytic_empty,series_empty];exact Jet.one
  | succ n hl ih =>
    have h₁ := ho n
    rw [U.analytic_step o hl,F.series_step _ _ _ hl]
    refine (U.interval_jet (by omega) (by omega)).mul
      (Jet.mul (Jet.reciprocal (U.interval_jet (by omega) (by omega)) hb.positive
        (U.value_diff hb _ _) (fun _ hx => U.invertible_at hb hx _ _)
        (h.reflect hs _ _)) ih)

end Intervals

end Cartesian.Family
end Kpz.Yangian.Corrected

