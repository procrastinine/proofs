import Kpz.Profile.JetRisk
import Kpz.Profile.WaveOriginTest

/-!
# Mean squared angular errors in the interior and at the source
-/
noncomputable section
open Real Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped ComplexConjugate Topology
namespace Kpz.Profile.Cut
open Kpz.LaxFamily Scatter.Cell Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {Ω : Type*} [MeasurableSpace Ω]
  {κ : Kernel ℝ Ω} [IsMarkovKernel κ] {J : JointRows hS q Q κ}

namespace JointRows.Continuation
open Jet
variable (A : J.Continuation)

variable {k C x : ℝ} {i : RowIndex d}

def Variation (C k : ℝ) (i : RowIndex d) (x : ℝ) (φ : Ω → ℝ) : Prop :=
  ∀ u : ℝ, let s := (i.2:ℝ)+1
    Integrable (fun z => (A.angle (k,z) i u - φ z)^2) (κ k) ∧
    (∫ z, (A.angle (k,z) i u - φ z)^2 ∂κ k) ≤
      C * Dk k^2 * (s+|u|+|x|)^2 * log (2*s) * (1+|u-x|)^2

omit [IsMarkovKernel κ] in
lemma angle_change (z : Ω) (i : RowIndex d) (k u v : ℝ) :
    (A.angle (k,z) i u - A.angle (k,z) i v)^2 =
      ‖A.θ (k,z) i u - A.θ (k,z) i v‖^2 := by
  have he (t : ℝ) : (A.angle (k,z) i t:ℂ) = A.θ (k,z) i t :=
    Complex.ext rfl ((A.phase i (k,z)).real t).symm
  rw [←he u,←he v,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]

variable {A}

omit [IsMarkovKernel κ] in
lemma Increments.angle (h : A.Increments C k) (hC : 0 < C) (i : RowIndex d) (x : ℝ) :
    A.Variation (2*C + 16) k i x (fun z => A.angle (k,z) i x) := by
  intro u s
  simp_rw [A.angle_change]
  refine ⟨(h i u x).1.1,(h i u x).1.2.trans ?_⟩
  have hl : 0 ≤ log (2*s) := log_nonneg (by unfold s; linarith [Nat.cast_nonneg (α := ℝ) i.2])
  change C * Dk k^2 * (s+|u|+|x|)^2 * log (2*s) * |u-x|^2 ≤ _
  gcongr <;> linarith

private lemma angular_origin {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a b : Ω → ℝ}
    (hm : Measurable a) (hp : ∀ᵐ z ∂μ, b z = -k)
    (hi : Integrable (fun z => (a z - b z)^2) μ) :
    Integrable (fun z => (a z-0)^2) μ ∧
    (∫ z, (a z-0)^2 ∂μ) ≤ 2*(∫ z, (a z-b z)^2 ∂μ) + 2*k^2 := by
  have hle : ∀ᵐ z ∂μ, (a z-0)^2 ≤ 2*(a z-b z)^2+2*k^2 := by
    filter_upwards [hp] with z hz
    rw [hz]
    nlinarith only [sq_nonneg (a z+2*k)]
  have hm' := (hi.const_mul 2).add (integrable_const (2*k^2))
  have hint : Integrable (fun z => (a z-0)^2) μ := by
    refine hm'.mono' (by fun_prop) ?_
    filter_upwards [hle] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hz
  refine ⟨hint,?_⟩
  have h : (∫ z, (a z-0)^2 ∂μ) ≤ ∫ z, 2*(a z-b z)^2+2*k^2 ∂μ :=
    integral_mono_ae hint hm' hle
  rwa [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at h

lemma Increments.at_origin [NeZero (d-1)] (h : A.Increments C k) (hC : 0 < C)
    (ho : A.Origin k) (hk : |k| ≤ π) :
    A.Variation (2*C + 16) k (0,0) 0 (fun _ => 0) := by
  intro u s
  have hz : ∀ᵐ z ∂κ k, A.angle (k,z) (0,0) 0 = -k := by
    filter_upwards [ho.1] with z he
    unfold JointRows.Continuation.angle
    simp only [Complex.ofReal_zero,he,Complex.ofReal_re]
  have ha := (h (0,0) u 0).1
  simp_rw [←A.angle_change] at ha
  obtain ⟨hint,hb⟩ := angular_origin (A.measurable_angle k (0,0) u) hz ha.1
  refine ⟨hint,hb.trans ?_⟩
  have hd : |k| ≤ 2*Dk k := by
    have hh := Dk_ge_abs_jordan hk
    have hc : 1/2 ≤ 2/π := by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_four]
    linarith only [hh,mul_le_mul_of_nonneg_right hc (abs_nonneg k)]
  have hk' : k^2 ≤ 4*Dk k^2 := by
    have := pow_le_pow_left₀ (abs_nonneg k) hd 2
    rw [sq_abs] at this
    linarith only [this]
  have hs : s = 1 := by simp [s]
  have hl := (Angle.log_scale (le_of_eq hs.symm)).1
  have hl' : 0 ≤ log (2*s) := le_trans (by norm_num : (0:ℝ) ≤ 1/2) hl
  have hu : 1 ≤ (s+|u|+|(0:ℝ)|)^2 := one_le_pow₀ (by linarith [abs_nonneg u,abs_nonneg (0:ℝ)])
  have hv : 1 ≤ (1+|u-0|)^2 := one_le_pow₀ (by linarith [abs_nonneg (u-0)])
  have hg : 2*k^2 ≤ 16 * Dk k^2 * (s+|u|+|(0:ℝ)|)^2 * log (2*s) * (1+|u-0|)^2 := by
    calc
      _ ≤ 16 * Dk k^2 * 1 * (1/2) * 1 := by linarith only [hk']
      _ ≤ _ := by gcongr
  have hh : C * Dk k^2 * (s+|u|+|(0:ℝ)|)^2 * log (2*s) * |u-0|^2 ≤
      C * Dk k^2 * (s+|u|+|(0:ℝ)|)^2 * log (2*s) * (1+|u-0|)^2 := by
    gcongr; linarith
  exact (add_le_add (mul_le_mul_of_nonneg_left (ha.2.trans hh) (by norm_num : (0:ℝ) ≤ 2)) hg).trans_eq
    (by ring)


end JointRows.Continuation
end Kpz.Profile.Cut
