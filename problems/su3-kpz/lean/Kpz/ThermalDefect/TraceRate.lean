import Kpz.ThermalDefect.LogAt

/-!
# The trace of a logarithmic derivative

All three matrices can have different scalar normalizations. The
unnormalized trace identity fixes the relative contribution of the
three scalar terms.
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

variable {U : ℂ → Term ι d} {W : ℂ → Term κ d} {V : ℂ → Term μ d}
    {z e f g : ℂ} {p : ℝ}

omit [NeZero d] in
lemma TraceSplit.displaced (h : TraceSplit U W V p) (z : ℂ) :
    TraceSplit (displaced U z) (displaced W z) (displaced V z) p :=
  h.substitute (fun t : ℝ => TraceTest.atIndex (z-t))

omit [NeZero d] in
lemma LogAt.at_origin (h : LogAt U z X e) :
    HasRateAt (displaced U z) (fun _ => X + e • 1) 0 0 := by
  have he : LogAt U (z-((0:ℝ):ℂ)) X e := by simpa using h
  exact he.rate (by simp)

theorem TraceSplit.logAt [Nonempty ι] [Nonempty κ] [Nonempty μ]
    (h : TraceSplit U W V p)
    (hx : LogAt U z X e) (hy : LogAt W z Y f) (hz : LogAt V z Z g) :
    Complex.I * (ntr X + e) = (1-(p:ℂ)) * (Complex.I * (ntr Z + g)) +
      p * (Complex.I * (ntr Y + f)) := by
  have h₀ := rates_mem hx.at_origin hy.at_origin hz.at_origin
  have hr : TraceSplit (fun _ : Unit => X + e • 1)
      (fun _ => Y + f • 1) (fun _ => Z + g • 1) p :=
    TraceSplit.apply (h.displaced z) (fun _ => h₀)
  have r := hr.mean ()
  simp only [ntr_add,ntr_smul,ntr_one,mul_one] at r
  rw [r]
  ring

omit [NeZero d] in
theorem LogAt.ordered {z x y : ℂ} (hx : IsUnit (U (z+x))) (hy : IsUnit (W (z+y)))
    (ha : DifferentiableAt ℂ U (z+x)) (hb : DifferentiableAt ℂ W (z+y)) :
    LogAt (fun w => ordered U W (w+x) (w+y)) z
      (incoming (tangent U (z+x)) (W (z+y)) (tangent W (z+y))) 0 := by
  have h := (((LogAt.of_unit hx ha).shift).map (gA κ)).product
    (((LogAt.of_unit hy hb).shift).map (gB ι))
  rw [zero_add,inverse_map hy] at h
  exact h

end Kpz.ThermalDefect
