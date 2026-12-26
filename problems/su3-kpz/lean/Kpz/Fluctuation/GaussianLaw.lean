import Kpz.Fluctuation.LinearProbe
import Kpz.ModeExclusion.Gaussian
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# The Gaussian law of the initial field

Every finite real linear combination of colour increments has a
centered Gaussian distribution. Its variance is the integral of the
normalized square trace of the step profile.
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

open Kpz.ModeExclusion.Quantum

variable {Z : ℕ → Hs d} {F : Window d L}

variable {A B : Operator d}

open MeasureTheory WeakDual
open scoped IsMulCommutative ENNReal CompactlySupported

variable {V : Space d ≃ₗᵢ[ℂ] Space d}

variable {M : ℕ → ℕ} (hb : Located b) (hL : Sized L)

open ProbabilityTheory
open scoped NNReal
variable {v w : Space d}

def reading (v : Space d) (ω : Points d) := (random d v ω).re

@[fun_prop]
lemma reading_measurable (v : Space d) : Measurable (reading v) :=
  Complex.measurable_re.comp (Lp.stronglyMeasurable _).measurable

lemma RealVector.read (h : RealVector v) :
    (fun ω => (reading v ω:ℂ)) =ᵐ[fieldLaw d] random d v := by
  filter_upwards [h] with ω he
  apply Complex.ext
  · exact Complex.ofReal_re _
  · exact (Complex.ofReal_im _).trans he.symm

lemma RealVector.charFun (h : RealVector v) (r : ℝ) :
    MeasureTheory.charFun ((fieldLaw d).map (reading v)) r =
      ∫ ω, phase ((r:ℂ) • v) ω ∂fieldLaw d := by
  rw [charFun_apply_real,integral_map (reading_measurable v).aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ => Complex.exp (r*x*Complex.I))
      ((fieldLaw d).map (reading v)))]
  apply integral_congr_ae
  filter_upwards [h.read,Lp.coeFn_smul (r:ℂ) (random d v)] with ω he hw
  rw [phase,map_smul,hw,Pi.smul_apply,smul_eq_mul,he,mul_comm _ Complex.I]

lemma l2_real_inner {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (x y : Lp ℂ 2 μ) :
    (⟪x,y⟫_ℂ).re = ∫ ω, (⟪x ω,y ω⟫_ℂ).re ∂μ := by
  rw [L2.inner_def]
  exact (integral_re (L2.integrable_inner (𝕜:=ℂ) x y)).symm

lemma real_inner_integral (x y : Space d) :
    (⟪x,y⟫_ℂ).re = ∫ ω, (⟪random d x ω,random d y ω⟫_ℂ).re ∂fieldLaw d := by
  exact (congrArg Complex.re ((random d).inner_map_map x y).symm).trans (l2_real_inner _ _)

lemma reading_mean (v : Space d) :
    ∫ ω, reading v ω ∂fieldLaw d = (⟪unitVec d,v⟫_ℂ).re := by
  rw [real_inner_integral]
  apply integral_congr_ae
  filter_upwards [random_unit d] with ω he
  simp only [he,reading,RCLike.inner_apply,map_one,mul_one]

lemma RealVector.second (h : RealVector v) :
    ∫ ω, reading v ω ^ 2 ∂fieldLaw d = ‖v‖^2 := by
  have he : (⟪v,v⟫_ℂ).re = ‖v‖^2 := (norm_sq_eq_re_inner (𝕜:=ℂ) v).symm
  rw [← he,real_inner_integral]
  apply integral_congr_ae
  filter_upwards [h.read] with ω hω
  rw [← hω,RCLike.inner_apply]
  simp [sq]

theorem Pulse.gaussian (l : List (Pulse d L)) {a : ℝ} (ha : Tendsto (scale L) atTop (𝓝 a)) :
    HasLaw (reading (Pulse.sumField hb l)) (gaussianReal 0 (Pulse.size l a)) (fieldLaw d) := by
  have hr := Pulse.real_sum hb ⟨_,ha⟩ l
  refine ⟨(reading_measurable _).aemeasurable,Measure.ext_of_charFun ?_⟩
  funext r
  rw [hr.charFun,Pulse.phase_integral hb l ha,charFun_gaussianReal]
  push_cast
  congr 1
  ring

theorem Pulse.variance_norm (l : List (Pulse d L)) {a : ℝ}
    (ha : Tendsto (scale L) atTop (𝓝 a)) :
    ‖Pulse.sumField hb l‖^2 = (Pulse.size l a : ℝ) :=
  (Pulse.real_sum hb ⟨_,ha⟩ l).second.symm.trans
    (Kpz.ModeExclusion.Normal.second (Pulse.gaussian hb l ha))

theorem LinearProbe.law (hv : LinearProbe v) :
    HasLaw (reading v) (gaussianReal 0 (‖v‖^2).toNNReal) (fieldLaw d) := by
  obtain ⟨b,L,hb,⟨a,ha⟩,l,rfl⟩ := hv
  rw [Pulse.variance_norm hb l ha,Real.toNNReal_coe]
  exact Pulse.gaussian hb l ha

lemma LinearProbe.mean (hv : LinearProbe v) : (⟪unitVec d,v⟫_ℂ).re = 0 := by
  rw [← reading_mean]
  exact hv.law.integral_eq.trans integral_id_gaussianReal

theorem LinearProbe.gaussian (hv : LinearProbe v) :
    HasGaussianLaw (reading v) (fieldLaw d) := by
  refine ⟨(reading_measurable _).aemeasurable,?_⟩
  rw [hv.law.map_eq]
  infer_instance

end Kpz.Fluctuation
