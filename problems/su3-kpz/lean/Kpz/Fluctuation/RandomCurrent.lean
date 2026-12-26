import Kpz.Fluctuation.ContinuumRamp
import Kpz.Fluctuation.GeneratorAction

/-!
# The integrated current as a real random variable

The averages of real increments have zero imaginary part in L². This
persists in the limit, so the Hilbert space pairing of two transfers
is the expectation of the product of the real observations.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.Transport Kpz.Fibre Kpz.Profile.Cut Kpz.ZeroMomentum

variable {q : Mat (Fin d)} {b : ℕ → ℤ} {t : ℝ} {X Y : ℕ → Hs d}

open UniformSpace

open MeasureTheory

def imaginaryVariable (d : ℕ) [NeZero d] : Space d →L[ℝ] Lp ℝ 2 (fieldLaw d) :=
  (Complex.imCLM.compLpL 2 (fieldLaw d)).comp
    ((random d).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)

lemma real_iff_imaginary (v : Space d) :
    RealVector v ↔ imaginaryVariable d v = 0 := by
  have he : ∀ᵐ ω ∂fieldLaw d, imaginaryVariable d v ω = (random d v ω).im :=
    Complex.imCLM.coeFn_compLp (random d v)
  constructor
  · intro h
    apply Lp.ext
    filter_upwards [he,h,Lp.coeFn_zero ℝ 2 (fieldLaw d)] with ω h₁ h₂ h₃
    exact h₁.trans (h₂.trans h₃.symm)
  · intro h
    rw [h] at he
    filter_upwards [he,Lp.coeFn_zero ℝ 2 (fieldLaw d)] with ω h₁ h₂
    exact h₁.symm.trans h₂

set_option maxHeartbeats 800000 in
lemma fieldRamp_real (hh : qᴴ = q) (ht : trace q = 0) (R : ℝ) :
    RealVector (fieldRamp ht R) := by
  rw [real_iff_imaginary,fieldRamp,map_smul,
    ← (imaginaryVariable d).integral_comp_comm (leftIncrement_integrable ht R)]
  suffices (∫ x in Set.Ioc 0 R, imaginaryVariable d (leftIncrement ht x)) = 0 by
    rw [this,smul_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  change imaginaryVariable d (leftIncrement ht x) = 0
  rw [← real_iff_imaginary,leftIncrement_eq ht hx.1.le]
  have h : Sized (cells x) := ⟨x,cells_limit hx.1.le⟩
  exact (linear_probe (located_left h) h hh ht).real

theorem flux_real (hd : 2 ≤ d) (hh : qᴴ = q) (hq : q ≠ 0) (ht : trace q = 0)
    (t : ℝ) : RealVector (flux hd hh ht t) := by
  rw [real_iff_imaginary]
  refine tendsto_nhds_unique (((imaginaryVariable d).continuous.tendsto _).comp
    (flux_integral ht hd hh hq t)) (tendsto_const_nhds.congr fun R => ?_)
  symm
  exact (real_iff_imaginary _).mp ((fieldRamp_real hh ht R).sub
    (RealVector.substitute (flow_substitutes hd t) (fieldRamp_real hh ht R)))

theorem flux_mean (hd : 2 ≤ d) (hh : qᴴ = q) (hq : q ≠ 0) (ht : trace q = 0) (t : ℝ) :
    ∫ ω, reading (flux hd hh ht t) ω ∂fieldLaw d = 0 := by
  rw [reading_mean]
  suffices ⟪unitVec d,flux hd hh ht t⟫_ℂ = 0 by rw [this]; rfl
  refine tendsto_nhds_unique (tendsto_const_nhds.inner (𝕜:=ℂ) (flux_integral ht hd hh hq t))
    (tendsto_const_nhds.congr fun R => ?_)
  have h := (flow hd t).inner_map_map (unitVec d) (fieldRamp ht R)
  rw [(flow_substitutes hd t).fixed] at h
  rw [inner_sub_right,h,sub_self]

theorem flux_product {G : ℝ → ℝ} (h : StrongLimit q G) (hd : 2 ≤ d)
    (hh : qᴴ = q) (hq : q ≠ 0) (ht : trace q = 0) {r : Mat (Fin d)}
    (hr : rᴴ = r) (hr₀ : r ≠ 0) (hr' : trace r = 0) (s t : ℝ) :
    (∫ ω, reading (flux hd hr hr' s) ω * reading (flux hd hh ht t) ω ∂fieldLaw d) =
      (covariance q r G s t).re := by
  rw [← flux_covariance h hd hh hq ht hr hr' s t,real_inner_integral]
  apply integral_congr_ae
  filter_upwards [(flux_real hd hr hr₀ hr' s).read,(flux_real hd hh hq ht t).read]
    with ω h₁ h₂
  rw [← h₁,← h₂,RCLike.inner_apply]
  simp [mul_comm]

theorem flux_read_cocycle (hd : 2 ≤ d) (hh : qᴴ = q) (ht : trace q = 0) (s t : ℝ) :
    ∀ᵐ ω ∂fieldLaw d, reading (flux hd hh ht (s+t)) ω =
      reading (flux hd hh ht s) ω + reading (flux hd hh ht t) (fieldTime hd s ω) := by
  let x := flux hd hh ht s
  let y := flux hd hh ht t
  rw [flux_cocycle]
  change ∀ᵐ ω ∂fieldLaw d, reading (x+flow hd s y) ω = _
  unfold reading
  rw [map_add]
  filter_upwards [Lp.coeFn_add (random d x) (random d (flow hd s y)),
    (flow_substitutes hd s).substitute_ae y] with ω he hv
  rw [he,Pi.add_apply,hv,Complex.add_re]
  rfl

end Kpz.Fluctuation
