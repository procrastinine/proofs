module

public import Kpz.Profile.WaveSquareTable
public import Kpz.Profile.WaveSquareCoordinates
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Analytic factorization of the four edges

The reordering identity is initially known on one small disk about the
common origin. All four limits are entire in their own variables, so the
same identity holds at every point away from the two poles.
-/

@[expose] public section

noncomputable section

open Matrix Set Metric Filter
open scoped Topology ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk.Table

variable {n : ℕ} {A : Table n}

def Entire (A : Table n) := ∀ i : Address n, Differentiable ℂ (A i)

def Balanced (A : Table n) (w : ℂ) :=
  A.P w * A.Q (localize 1 w) = A.R (localize 1 w) * A.S w

structure Factorization (A : Table n) : Prop where
  entire : A.Entire
  origin : ∀ e o, A.read e o 0 = 1
  reflect : ∀ e o z, (A.read e o (conj z))ᴴ * A.read e o z = 1
  det : ∀ e o z, (A.read e o z).det = 1
  balance : ∀ w : ℂ, w ≠ -1 → A.Balanced w

lemma Entire.entry (h : A.Entire) (e o : Bool) (i j : Fin n) :
    Differentiable ℂ (fun w => A.read e o w i j) := h (e,o,i,j)

lemma Entire.continue_balance (h : A.Entire)
    (he : ∀ᶠ w in 𝓝 0, A.Balanced w) {z : ℂ} (hz : z ≠ -1) :
    A.Balanced z := by
  let U : Set ℂ := ({-1} : Set ℂ)ᶜ
  have hu : IsOpen U := isClosed_singleton.isOpen_compl
  have hc : IsPreconnected U :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (-1:ℂ)).isPreconnected
  have ho : (0:ℂ) ∈ U := by simp [U]
  have hd (w : ℂ) (hw : w ∈ U) : DifferentiableAt ℂ (localize 1) w := by
    change w ≠ -1 at hw
    unfold localize
    exact differentiableAt_id.div
      ((differentiableAt_id.const_mul ((1:ℝ):ℂ)).const_add 1) (by
        simpa [add_comm,add_eq_zero_iff_eq_neg] using hw)
  unfold Balanced
  ext i j
  have hl : DifferentiableOn ℂ (fun w => (A.P w * A.Q (localize 1 w)) i j) U := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    simp only [Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun k _ => (h.entry false false i k w).mul
      ((h.entry true false k j _).comp w (hd w hw))
  have hr : DifferentiableOn ℂ (fun w => (A.R (localize 1 w) * A.S w) i j) U := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    simp only [Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun k _ => ((h.entry true true i k _).comp w
      (hd w hw)).mul (h.entry false true k j w)
  exact (hl.analyticOnNhd hu).eqOn_of_preconnected_of_eventuallyEq (hr.analyticOnNhd hu)
    hc ho (he.mono fun _ hw => congrArg (fun M => M i j) hw) (show z ∈ U from hz)

end Kpz.Profile.UniformColour.Certificate.Square.Disk.Table
