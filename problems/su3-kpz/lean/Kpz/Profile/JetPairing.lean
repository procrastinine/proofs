import Kpz.Profile.JetBranches
import Kpz.Profile.WaveLiftEstimate

/-!
# Testing the two fusion channels at a common rapidity

The coefficient of the paired row minus the fused row depends on the
reference angle alone. The remaining terms are controlled by squared
distances and the cost of replacing a lifted angle by its sine.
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
variable {k t u x : ℝ} {i : RowIndex d}

def angle (p : ℝ × Ω) (i : RowIndex d) (u : ℝ) := (A.θ p i u).re

omit [IsMarkovKernel κ] in
theorem angle_eq (p : ℝ × Ω) (i : RowIndex d) (u : ℝ) :
    Angle.unit (A.angle p i u) = A.F p i u := by
  have h : (A.θ p i u).im = 0 := (A.phase i p).real u
  have he : (A.angle p i u:ℂ) = A.θ p i u := by
    apply Complex.ext <;> simp [angle,h]
  rw [Angle.unit,he,mul_comm]
  exact (A.phase i p).exponential _ (strip_real u)

omit [IsMarkovKernel κ] in
lemma measurable_angle (k : ℝ) (i : RowIndex d) (u : ℝ) :
    Measurable (fun z => A.angle (k,z) i u) :=
  (A.measurable_θ.comp (measurable_prodMk_left.prodMk
    (measurable_const (a := (i,(u:ℂ)))))).re

def parts (p : ℝ × Ω) (i : RowIndex d) (u : ℝ) :=
  mix i (fun a s => (A.extended p a s u).im)

def risk (p : ℝ × Ω) (i : RowIndex d) (u : ℝ) :=
  mix i (fun a s => ‖A.extended p a s u - A.F p i u‖^2)

lemma parts_test (k : ℝ) (Z : Test Ω) (i : RowIndex d) (u : ℝ) :
    Integrable (fun z => Z.z z * A.parts (k,z) i u) (κ k) ∧
    (∫ z, Z.z z * A.parts (k,z) i u ∂κ k) =
      (A.realRows.response k Z).outward i.1 i.2 u := by
  let g := fun z a s => (A.extended (k,z) a s u).im
  have hi (a s : ℕ) : Integrable (fun z => g z a s) (κ k) := by
    have hm : Measurable (fun z => g z a s) :=
      ((A.measurable_extended a s).comp
        (measurable_const.prodMk measurable_prodMk_left)).im
    refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans_eq (A.extended_unit _ _ _ _)
  obtain ⟨hi',he⟩ := mix_test Z i (g := g) hi
  refine ⟨hi',he.trans (mix_outward _ i u _ ?_ ?_ ?_ ?_)⟩
  · intro s
    simp [g,A.extended_boundary _ (Or.inl (rfl : (0:ℕ) = 0))]
  · intro s
    simp [g,A.extended_boundary _ (Or.inr (Or.inl (le_refl d)))]
  · intro a
    simp [g,A.extended_boundary _ (Or.inr (Or.inr (rfl : (0:ℕ) = 0)))]
  · intro j
    rw [A.realRows_test]
    simp only [g, height, A.extended_index]

omit [IsMarkovKernel κ] in
lemma channel_estimate (p : ℝ × Ω) (i : RowIndex d) (x u : ℝ) {t : ℝ} (ht : |t| < 1) :
    |cos x * (A.H p i u t + 2*A.angle p i u) + 2*offset x -
      A.parts p i u - (Jet.direction x * (A.pairPhase p i u t - A.fused p i u)).im| ≤
      |Angle.defect (A.H p i u t)| + A.penalty p i u t +
        24*(A.angle p i u - x)^2 + 2*A.risk p i u := by
  let a := height i.1
  let s := i.2+1
  have h := fusion_remainder x (A.angle p i u) (A.H p i u t)
    (weight_mem i).1 (weight_mem i).2
    (A.extended_unit p a (s-1) u) (A.extended_unit p a (s+1) u)
    (A.extended_unit p (a-1) s u) (A.extended_unit p (a+1) s u)
  rw [A.angle_eq,←A.pairPhase_eq _ _ _ ht] at h
  exact h

end JointRows.Continuation
end Kpz.Profile.Cut
