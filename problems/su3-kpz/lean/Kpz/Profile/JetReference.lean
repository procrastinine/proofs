import Kpz.Profile.JetPairing
import Kpz.Profile.JetSide
import Kpz.Profile.WaveOriginTest

/-!
# Linearizing the sine at one angle on both sides of the strip

The source uses the value and derivative of the lifted phase at the
origin. In the interior, the angle at the observation point gives a
linear function of the phase that agrees there with its sine.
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

variable {k t x : ℝ} {i : RowIndex d} {φ : Ω → ℝ}

def Regular (k : ℝ) : Prop :=
  ∀ (i : RowIndex d) (Z : Test Ω) (t : ℝ), 0 < t → t < 1 →
    (∃ C : ℝ, Strip.Bounds (fun w => ∫ z, (Z.z z:ℂ) * A.θ (k,z) i w ∂κ k) t C) ∧
    ∀ w : ℂ, |w.im| ≤ t/2 → Integrable (fun z => A.θ (k,z) i w) (κ k) ∧
      Integrable (fun z => (Z.z z:ℂ) * A.θ (k,z) i w) (κ k)

lemma regular (hJ : J.Physical) : ∀ᵐ k ∂brillouin, A.Regular k := by
  filter_upwards [A.harmonic_tests hJ] with k he i Z t ht ht'
  obtain ⟨C,hC,h⟩ := (he i Z).2 t ht'
  refine ⟨⟨C,ht,ht'.le,hC.le,fun w hw => (he i Z).1 w ?_,
    fun w hw => (h w hw).2.2.2⟩,fun w hw => ⟨(h w hw).1,(h w hw).2.1⟩⟩
  change |w.im| < 1/2
  linarith

def rotatedTest (Z : Test Ω) (hφ : Measurable φ) : Test Ω where
  z z := Z.z z * cos (φ z)
  measurable := Z.measurable.mul (continuous_cos.measurable.comp hφ)
  bound z := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (Z.bound _)

def pairTest (Z : Test Ω) (φ : Ω → ℝ) (z : Ω) := (Z.z z:ℂ) * Jet.direction (φ z)

lemma pairTest_measurable (Z : Test Ω) (hφ : Measurable φ) :
    Measurable (pairTest Z φ) := by
  have h : Continuous Jet.direction := by unfold Jet.direction Angle.unit; fun_prop
  exact (Complex.measurable_ofReal.comp Z.measurable).mul (h.measurable.comp hφ)

lemma pairTest_bound (Z : Test Ω) (φ : Ω → ℝ) (z : Ω) : ‖pairTest Z φ z‖ ≤ 1 := by
  rw [pairTest,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (direction_bound _)).trans (Z.bound _)

def affineTest (k : ℝ) (i : RowIndex d) (Z : Test Ω) (φ : Ω → ℝ) (w : ℂ) : ℂ :=
  (∫ z, ((Z.z z * cos (φ z)):ℝ) * A.θ (k,z) i w ∂κ k) +
    ((∫ z, Z.z z * offset (φ z) ∂κ k : ℝ):ℂ)

omit [IsMarkovKernel κ] in
lemma affineTest_zero (k : ℝ) (i : RowIndex d) (Z : Test Ω) :
    A.affineTest k i Z (fun _ => 0) =
      fun w => ∫ z, (Z.z z:ℂ) * A.θ (k,z) i w ∂κ k := by
  funext w
  simp [affineTest,offset]

variable {A}

omit [IsMarkovKernel κ] in
lemma Regular.affine (h : A.Regular k) (Z : Test Ω) (hφ : Measurable φ)
    (ht : 0 < t) (ht' : t < 1) (i : RowIndex d) :
    ∃ C : ℝ, Strip.Bounds (A.affineTest k i Z φ) t C := by
  obtain ⟨C,hg⟩ := (h i (rotatedTest Z hφ) t ht ht').1
  let b := ((∫ z, Z.z z * offset (φ z) ∂κ k : ℝ):ℂ)
  refine ⟨C + ‖b‖,ht,ht'.le,add_nonneg hg.nonneg (norm_nonneg _),
    fun w hw => (hg.regular w hw).add analyticAt_const,fun w hw => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hg.upper w hw)
    (le_mul_of_one_le_right (norm_nonneg _) (one_le_exp (abs_nonneg _))))

lemma offset_int (hφ : Integrable φ (κ k)) : Integrable (fun z => offset (φ z)) (κ k) := by
  have hm := hφ.aestronglyMeasurable
  have hs : Integrable (fun z => sin (φ z)) (κ k) :=
    (integrable_const (1:ℝ)).mono' (continuous_sin.comp_aestronglyMeasurable hm)
      (.of_forall fun z => (Real.norm_eq_abs _).le.trans (abs_sin_le_one _))
  refine hs.sub (hφ.norm.mono' (hm.mul (continuous_cos.comp_aestronglyMeasurable hm))
    (.of_forall fun z => ?_))
  rw [norm_mul,Real.norm_eq_abs (cos _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)

lemma Regular.evaluate (h : A.Regular k) (Z : Test Ω) (hφ : Measurable φ)
    (hi : Integrable φ (κ k)) (ht : 0 < t) (ht' : t < 1)
    (i : RowIndex d) (w : ℂ) (hw : |w.im| ≤ t/2) :
    Integrable (fun z => Z.z z * (cos (φ z)*(A.θ (k,z) i w).re + offset (φ z))) (κ k) ∧
    (A.affineTest k i Z φ w).re =
      ∫ z, Z.z z * (cos (φ z)*(A.θ (k,z) i w).re + offset (φ z)) ∂κ k := by
  have hf := ((h i (rotatedTest Z hφ) t ht ht').2 w hw).2
  have hg := Z.integrable (offset_int hi)
  have eq (z : Ω) : Z.z z * (cos (φ z)*(A.θ (k,z) i w).re + offset (φ z)) =
      (((rotatedTest Z hφ).z z:ℂ) * A.θ (k,z) i w).re + Z.z z * offset (φ z) := by
    rw [Complex.re_ofReal_mul,rotatedTest]; dsimp; ring
  simp_rw [eq]
  refine ⟨hf.re.add hg,?_⟩
  have hr : Integrable (fun z => (((rotatedTest Z hφ).z z:ℂ) * A.θ (k,z) i w).re) (κ k) := hf.re
  rw [integral_add hr hg,affineTest,Complex.add_re,Complex.ofReal_re]
  exact congrArg (· + _) (integral_re hf).symm

lemma Regular.sides (h : A.Regular k) (Z : Test Ω) (hφ : Measurable φ)
    (hi : Integrable φ (κ k)) (ht : 0 < t) (ht' : t < 1)
    (i : RowIndex d) (u : ℝ) :
    let g := fun z => Z.z z * (cos (φ z) * (A.H (k,z) i u t + 2*A.angle (k,z) i u) +
      2*offset (φ z))
    Integrable g (κ k) ∧ Strip.sides (A.affineTest k i Z φ) t u = ∫ z, g z ∂κ k := by
  have hp := h.evaluate Z hφ hi ht ht' i (Strip.edge u (t/2))
    (by rw [Strip.edge_im,abs_of_pos (by positivity)])
  have hm := h.evaluate Z hφ hi ht ht' i (Strip.edge u (-t/2))
    (by rw [Strip.edge_im,neg_div,abs_neg,abs_of_pos (by positivity)])
  intro g
  have h₁ : Strip.edge u (t/2) = Scatter.upperPoint u t := by
    unfold Strip.edge Scatter.upperPoint; push_cast; ring
  have h₂ : Strip.edge u (-t/2) = conj (Scatter.upperPoint u t) := by
    unfold Strip.edge Scatter.upperPoint; push_cast; simp [map_ofNat]; ring
  have he (z : Ω) : g z = Z.z z * (cos (φ z)*(A.θ (k,z) i (Strip.edge u (-t/2))).re +
      offset (φ z)) + Z.z z * (cos (φ z)*(A.θ (k,z) i (Strip.edge u (t/2))).re +
      offset (φ z)) := by
    simp only [g,h₁,h₂,H,angle,Complex.sub_re,Complex.add_re,Complex.mul_re,
      Complex.re_ofNat,Complex.im_ofNat]
    ring
  refine ⟨(hm.1.add hp.1).congr (.of_forall fun z => (he z).symm),?_⟩
  rw [Strip.sides,Complex.add_re,hm.2,hp.2,←integral_add hm.1 hp.1]
  exact integral_congr_ae (.of_forall fun z => (he z).symm)



omit [IsMarkovKernel κ] in
lemma Regular.angle_int (h : A.Regular k) (Z : Test Ω) (i : RowIndex d) (x : ℝ) :
    Integrable (fun z => A.angle (k,z) i x) (κ k) :=
  ((h i Z (1/2) (by norm_num) (by norm_num)).2 x (by simp; norm_num)).1.re

lemma Regular.at_angle (h : A.Regular k) (Z : Test Ω) (ht : 0 < t) (ht' : t < 1)
    (i : RowIndex d) (x : ℝ) :
    (∫ u, Strip.density 0 t (u-x) *
      Strip.sides (A.affineTest k i Z (fun z => A.angle (k,z) i x)) t u) =
        (A.realRows.response k Z).p i x := by
  have hm := A.measurable_angle k i x
  obtain ⟨C,hC⟩ := h.affine Z hm ht ht' i
  rw [hC.extension x,(h.evaluate Z hm (h.angle_int Z i x) ht ht' i x
    (by rw [Complex.ofReal_im,abs_zero]; positivity)).2,A.realRows_test]
  apply integral_congr_ae
  filter_upwards with z
  rw [←A.angle_eq (k,z) i x,Angle.unit_im,offset,angle]
  ring

variable [NeZero (d-1)]

omit [IsMarkovKernel κ] in
lemma Regular.at_origin (h : A.Regular k) (ho : A.Origin k) (Z : Test Ω)
    (ht : 0 < t) (ht' : t < 1) (j : Fin 2) :
    (∫ u, Strip.density j t (u-0) *
      Strip.sides (A.affineTest k (0,0) Z (fun _ => 0)) t u) =
        A.realRows.testedSource j k Z := by
  obtain ⟨C,hC⟩ := (h (0,0) Z t ht ht').1
  rw [A.affineTest_zero, A.realRows_source]
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl|rfl
  · rw [hC.extension 0]
    have h₀ := ((h (0,0) Z t ht ht').2 (0:ℂ)
      (by rw [Complex.zero_im,abs_zero]; positivity)).2
    simp only [Complex.ofReal_zero]
    refine (integral_re h₀).symm.trans ?_
    apply integral_congr_ae
    filter_upwards [ho.1] with z hz
    rw [hz]
    change ((Z.z z:ℂ) * ((-k:ℝ):ℂ)).re = Z.z z * J.observable 0 k z
    rw [Complex.re_ofReal_mul,Complex.ofReal_re]
    simp [observable]
  · have h₁ : HasDerivAt
        (fun u : ℝ => (∫ z, (Z.z z:ℂ)*A.θ (k,z) (0,0) u ∂κ k).re)
        (∫ z, Z.z z * J.ω (k,z) ∂κ k) 0 := by
      have h₂ : HasDerivAt (fun w : ℂ => ∫ z, (Z.z z:ℂ)*A.θ (k,z) (0,0) w ∂κ k)
          ((∫ z, Z.z z * J.ω (k,z) ∂κ k:ℝ):ℂ) ((0:ℝ):ℂ) := by
        simpa using ho.2 Z
      exact h₂.real_of_complex
    simpa [testedSource,observable] using hC.derivative.unique h₁


end JointRows.Continuation
end Kpz.Profile.Cut
