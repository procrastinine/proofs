import Kpz.Headline.TraceAdjacent
import Kpz.Headline.TraceVersion
import Kpz.Profile.JetSolution

/-!
# A summable rate for the spatial and temporal phase tests

The same classical comparison can be applied at an auxiliary lattice
scale chosen as a power of the inverse window width. The logarithmic
factor in the finite-chain harmonic estimate then costs only a small
power of the width.
-/

noncomputable section

open Real Matrix Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω}
  {d : ℕ} [NeZero d] {q Q : Matrix (Fin d) (Fin d) ℂ}
  {F G : Ω → Fin (d-1) → ℝ × ℝ → ℂ}

open ProbabilityTheory Kpz.LaxFamily Kpz.Profile.Gauge Kpz.Profile.Cut.JointRows Angular.RankOne

variable [NeZero (d-1)] {C : Cutoff} {B H δ A L u v x t : ℝ}
  {Y : Type*} [MeasurableSpace Y] {κ : Kernel ℝ Y} [IsMarkovKernel κ]
  {n : ℕ} {S : Setting n d} {hS : IsDefiningSU S} {J : JointRows hS q Q κ}
  {hb : UniformBounds C d B}

lemma continuum_neighbour (h : J.VectorTheory hb H δ A)
    (hu : 4 < u) (hv : u ≤ v) (hv' : v ≤ 2*u)
    (hL : 1 ≤ L) (hx : 1+|x|+|t| ≤ L*u^(1/32:ℝ)) :
    continuumCost Q hb (inv_pos.mpr (by linarith : 0 < u))
      (inv_pos.mpr (by linarith : 0 < v)) x t ≤
       7*windowRemainder A H L * u^(-(1/3:ℝ)) := by
  have hn := h.neighbours hu (N := u^A) le_rfl hv hv' hL hx
  have hp := (abs_le.mp (h.paired hu (N := u^A) le_rfl hv hv' hL hx).2).1
  linarith only [hn,hp]

def Adjacent (D : Cut Ω) (G : Ω → Fin (d-1) → ℝ × ℝ → ℂ)
    (C : Cutoff) (L K : ℝ) : Prop :=
  ∀ {u v x t : ℝ}, 4 < u → u ≤ v → v ≤ 2*u → 1+|x|+|t| ≤ L*u^(1/32:ℝ) →
    Close D.ν (oscillation C G u⁻¹ x t) (oscillation C G v⁻¹ x t) (K*u^(-(1/6:ℝ)))

lemma adjacent_of_theory [SFinite D.ν] (h : J.VectorTheory hb H δ A)
    (hi : Isometry D G Q) (hm : ∀ i, Measurable (fun z : Ω × (ℝ × ℝ) => G z.1 i z.2))
    (hg : ∀ y i z, ‖G y i z‖ = 1) (hL : 1 ≤ L) :
    Adjacent D G C L (√(28*windowRemainder A H L)) := by
  intro u v x t hu hv hv' hx
  have hu₀ : 0 < u := by linarith
  have ho : 0 < windowRemainder A H L := remainder_positive h.power.growth h.one hL
  have w : Cell.Window C d B u⁻¹ (u^A) := h.window hu le_rfl le_rfl (by linarith)
  have w' : Cell.Window C d B v⁻¹ (u^A) := h.window hu le_rfl hv hv'
  obtain ⟨hi',hb'⟩ := hi.adjacent_cost hm hg w w' x t
  refine ⟨hi',le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow,sq_sqrt (by positivity),← Real.rpow_mul_natCast hu₀.le]
  norm_num
  have hc := continuum_neighbour h hu hv hv' hL hx
  apply hb'.trans
  convert mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 4) using 1
  ring_nf

theorem Model.adjacent (h : Model D F q) (hf : Version D F G)
    (C : Cutoff) (hL : 1 ≤ L) : ∃ K : ℝ, 0 < K ∧ Adjacent D G C L K := by
  let := h.finite
  obtain ⟨S,hS,hP,_⟩ := permLaxFamilyExists d h.dimension
  obtain ⟨κ,hκ,J,hJ⟩ := Kpz.Profile.Cut.exists_physical hS hP h.hermitian h.nonzero h.traceless
  have hr := (J.continuation h.hermitian h.traceless).harmonic hJ hP h.traceless
  obtain ⟨B,hb⟩ := uniform_bounds C (NeZero.one_le : 1 ≤ d)
  obtain ⟨H,δ,A,hv⟩ := (hr.derivative h.dimension h.hermitian h.traceless h.nonzero C).theory
    hb h.hermitian h.traceless h.nonzero
  have hp := remainder_positive hv.power.growth hv.one hL
  exact ⟨_,by positivity,adjacent_of_theory hv (hf.isometry h.isometry) hf.measurable hf.unit hL⟩

end Kpz.Headline.Static
