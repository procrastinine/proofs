import Kpz.Profile.ScatterGaugePhysicalVector
import Kpz.Profile.ScatterGaugeSuperposition

/-!
# The signed law for a Green window

The law and classical charge do not depend on the lattice scale. At
finite scale the common marks specify a quantized row or a null mark.
The relative multiplier compares the Poisson mean with the physical
evolution, retaining its positive damping.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Cut.JointRows
open Scatter Scatter.Cell Gauge

variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N x t k K B R H L δ u : ℝ}
  {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {ν : Measure X} [IsProbabilityMeasure ν] {r : ℝ≥0}
  {κ : Kernel ℝ Ω} [IsMarkovKernel κ] {F : ℝ × Ω → X → ℂ}
  {Z : ℝ × Ω → PhaseState} {μ : Measure PhaseState} [IsProbabilityMeasure μ]
variable {C : Cutoff} [NeZero (d-1)] (J : JointRows hS q Q κ)

def windowLaw (C : Cutoff) (d : ℕ) (hb : 1 ≤ B) (he : 0 < ε) (x t : ℝ) :
    SignedLaw (Cell.Mark d) where
  ρ := Cell.law d hb ε x t
  a := markHeight
  l := label he
  B := under (classicalRate C d ε x t)
  P := forward d

def windowField (C : Cutoff) (he : 0 < ε) (N x t : ℝ) : ℝ × Ω → Cell.Mark d → ℂ :=
  J.field (under (quantumRate C d ε N x t)) (markIndex he N) (fun y => N*rapidity y)

def windowMean (hb : UniformBounds C d B) (he : 0 < ε) (N x t : ℝ) :=
  (windowLaw C d hb.one he x t).mean (J.windowField C he N x t)

def relativeMean (hb : UniformBounds C d B) (he : 0 < ε) (N x t : ℝ) :=
  J.dynamics N (-x) (-t) * J.windowMean hb he N x t

def windowCost (hb : UniformBounds C d B) (he : 0 < ε) (N x t : ℝ) :=
  expense κ N (J.relativeMean hb he N x t)

theorem realization (w : Cell.Window C d B ε N) (hR : 0 < R) (hD : 16*d*B ≤ H)
    (he : 2/ε ≤ R) (x t : ℝ) :
    (windowLaw C d w.bounds.one w.positive x t).Realization J
      (J.windowField C w.positive N x t) N R (H*((1+|x|+|t|)/ε)^6) := by
  let u := w.distribution Q hR hD x t
  refine ⟨u.heights,u.widths,u.small,u.active,J.marked_measurable u,J.marked_unit u,
    u.A,u.W,J.marked_action u,u.marks,?_,u.matched⟩
  intro z hz
  have hu := mul_le_mul_of_nonneg_left (u.band z hz).1 hR.le
  change 1 ≤ R*(u.l z).r
  linarith only [hu,(div_le_iff₀ w.positive).mp he]

lemma relativeMean_le (hb : UniformBounds C d B) (he : 0 < ε) (N x t : ℝ)
    (p : ℝ × Ω) : ‖J.relativeMean hb he N x t p‖ ≤ 1 := by
  rw [relativeMean,Pi.mul_apply,norm_mul,dynamics,Angle.norm_unit,one_mul]
  exact meanProduct_bound _ _ (J.field_unit _ _ _) p

lemma relativeMean_pair (hb : UniformBounds C d B) (he : 0 < ε) (hη : 0 < η) (N x t : ℝ) :
    J.relativeMean hb he N x t * J.relativeMean hb hη N (-x) (-t) =
    J.windowMean hb he N x t * J.windowMean hb hη N (-x) (-t) := by
  funext p
  simp only [relativeMean,Pi.mul_apply,dynamics,neg_neg]
  rw [mul_mul_mul_comm,←Angle.unit_add,
    show -x*(-(N^2)*p.1)+ -t*(N^3*J.ω p)+(x*(-(N^2)*p.1)+t*(N^3*J.ω p)) = 0 by ring,
    Angle.unit_zero,one_mul]

def listCoordinates (hb : UniformBounds C d B) (he : 0 < ε) (N x t : ℝ) :=
  let u := windowLaw C d hb.one he x t
  J.coordinates C (ε*N) N u.ρ.mass u.ρ.normalize (J.windowField C he N x t)

theorem window_deviation (w : Cell.Window C d B ε N) (x t : ℝ) :
    relativeCost (J.listCoordinates w.bounds w.positive N x t) N x t =ᵐ[brillouin ⊗ₘ κ]
      deviation (J.relativeMean w.bounds w.positive N x t) := by
  let u := w.distribution Q zero_lt_one (le_refl (16*d*B)) x t
  have hc := J.sampled_coordinates u w.bounds w.wide (w.samples Q zero_lt_one (le_refl _) x t)
  refine (relative_deviation hc (J.marked_measurable u) (J.marked_unit u) N).trans ?_
  have he : (fun p => Angle.unit (-chargeAngle N x t p.1
      (J.listCoordinates w.bounds w.positive N x t p)) * J.windowMean w.bounds w.positive N x t p)
      = J.relativeMean w.bounds w.positive N x t := by
    funext p
    simp only [relativeMean,Pi.mul_apply,chargeAngle,dynamics,neg_mul,←neg_add]
    rfl
  exact .of_forall (congrFun (congrArg deviation he))

theorem window_approximation (w : Cell.Window C d B ε N)
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0)
    (hc : Constants d B L H) (hD : 16*d*B ≤ H) (hn : 1 ≤ N) (hl : 1 ≤ log (2*N))
    (hK : 1 ≤ K) (hK' : K ≤ N^(1/10:ℝ))
    (hg : ∀ᵐ k ∂brillouin, |k| ≤ N^(-2+1/10:ℝ) → J.Derivative C L (ε*N) N k) (x t : ℝ) :
    Gauge.Approximation κ (J.listCoordinates w.bounds w.positive N x t)
      N x t (vectorBudget H N ε x t K) :=
  J.marked_approximation (w.distribution Q zero_lt_one hD x t)
    (w.samples Q zero_lt_one hD x t) hh ht hq w.bounds hc w.wide hn hl
    w.positive w.small hK hK' hg

end Kpz.Profile.Cut.JointRows
