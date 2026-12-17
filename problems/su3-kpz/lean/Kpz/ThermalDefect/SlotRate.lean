import Kpz.ThermalDefect.Placement
import Kpz.ThermalDefect.TraceRate

/-!
# Logarithmic derivatives on a physical subspace

All identities are local off the imaginary axis. In particular
there is no division by a polynomial at a singular centre.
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



open Kpz.Profile Kpz.Profile.Scatter
variable {ν σ : Type} [Fintype ν] [DecidableEq ν] [Fintype σ] [DecidableEq σ]
  {a s b m : ℕ}

open Kpz.ThermalState.Fusion

namespace Slots

variable {k c r : ℕ} [NeZero k]
  {R : RectangleModule ι k a s} {A : RectangleModule κ k c r}
  {U : ℂ → Term ι d} {V : ℂ → Term κ d}

def slotLog (a s b m : ℕ) := logDeriv (topPolynomial a s b m)

lemma top_differentiable (a s b m : ℕ) (z : ℂ) :
    DifferentiableAt ℂ (topPolynomial a s b m) z := by
  unfold topPolynomial
  exact (Finset.analyticAt_fun_prod _ fun _ _ => analyticAt_id.add analyticAt_const).differentiableAt

lemma shifted_log (a s b m : ℕ) (x z : ℂ) :
    logDeriv (fun w => topPolynomial a s b m (w+x)) z = slotLog a s b m (z+x) := by
  have he := (hasDerivAt_id' z).add_const x
  have ht := logDeriv_comp (g:=fun v => v+x) (x:=z) (top_differentiable a s b m (z+x)) he.differentiableAt
  rw [he.deriv,mul_one] at ht
  exact ht

variable {P : Placement k d b m} {z x y : ℂ}

def RegularGate (U : ℂ → Term ι d) (z : ℂ) : Prop :=
  IsUnit (U z) ∧ DifferentiableAt ℂ U z

omit [NeZero d] [NeZero k] in
theorem Placement.realizes.rates (h : P.realizes R U) (g : P.realizes A V)
    (hx : (z+x).re ≠ 0) (hy : (z+y).re ≠ 0)
    (hu : RegularGate U (z+x)) (hv : RegularGate V (z+y)) :
    LogAt (P.read (double R A x y)) z
      (incoming (tangent U (z+x)) (V (z+y)) (tangent V (z+y)))
      (slotLog a s b m (z+x) + slotLog c r b m (z+y)) := by
  have he := LogAt.ordered hu.1 hv.1 hu.2 hv.2
  have hd (a s : ℕ) (w : ℂ) :
      DifferentiableAt ℂ (fun u => topPolynomial a s b m (u+w)) z := by
    have h := (top_differentiable a s b m (z+w)).comp (f:=fun u => u+w) z
      ((hasDerivAt_id' z).add_const w).differentiableAt
    exact h
  have hl := (he.smul (hd c r y) (topPolynomial_regular hy)).smul (hd a s x)
    (topPolynomial_regular hx)
  rw [shifted_log,shifted_log,add_zero] at hl
  apply hl.congr
  have left : Continuous (fun u : ℂ => (u+x).re) := by fun_prop
  have right : Continuous (fun u : ℂ => (u+y).re) := by fun_prop
  filter_upwards [(left.tendsto z).eventually_ne hx,(right.tendsto z).eventually_ne hy]
    with u hu hv
  rw [h.stack g hu hv,smul_smul]

omit [NeZero d] [NeZero k] in
theorem Placement.realizes.centre_rate (h : P.realizes R U) (g : P.realizes A V)
    (hz : z.re ≠ 0) (hu : RegularGate U z) (hv : RegularGate V z) :
    LogAt (P.read (pencilMatrix (R.tensorPencil A))) z
      (incoming (tangent U z) (V z) (tangent V z))
      (slotLog a s b m z + slotLog c r b m z) := by
  have he : pencilMatrix (R.tensorPencil A) = double R A 0 0 := by
    ext1 t
    rw [double,add_zero,tensor]
  rw [he]
  simpa only [add_zero] using h.rates g (x:=0) (y:=0) (z:=z) (by simpa) (by simpa)
    (by simpa) (by simpa)

omit [NeZero d] [NeZero k] in
theorem Placement.realizes.edge_rate (h : P.realizes R U) (hz : z.re ≠ 0)
    (hu : RegularGate U (z+tip)) (hv : RegularGate U (z-tip)) :
    LogAt (P.read (shifted R 1)) z
      (incoming (tangent U (z+tip)) (U (z-tip)) (tangent U (z-tip)))
      (slotLog a s b m (z+tip) + slotLog a s b m (z-tip)) := by
  have he : shifted R 1 = double R R tip (-tip) := by
    ext1 t
    simp [shifted,double,sub_eq_add_neg]
  rw [he]
  simp only [sub_eq_add_neg] at hv ⊢
  exact h.rates h (by simpa [tip] using hz) (by simpa [tip] using hz) hu hv

end Slots
end Kpz.ThermalDefect
