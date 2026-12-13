import Kpz.Profile.ScatterGaugeShearSupport
import Kpz.Profile.ScatterGaugeProductShift
import Kpz.Profile.ScatterOpticalVariance

/-!
# Radii of the transported time marks

A common rescaled width and rapidity can be used at all scales. Even
at large rapidity, their radii then separate by the ratio of the
scales up to a numerical constant.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Shear
open Scatter Scatter.Cell Cut Contact Contact.Scales Optical

variable {d n m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N M T u x t k s B : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {C : Cutoff} {a : Fin (d-1)} {p : Place}

def timeMark (a : Fin (d-1)) (M : ℝ) (p : Place) : Mark d :=
  ((a,⌊M*p.1⌋₊-1),M*p.2)

lemma width_range (hp : p ∈ zone) (hM : 8 ≤ M) :
    1 ≤ ⌊M*p.1⌋₊ ∧ M/8 ≤ ⌊M*p.1⌋₊ ∧ (⌊M*p.1⌋₊:ℝ) ≤ 4*M := by
  change p.1 ∈ Icc (1/4) 4 at hp
  have h₁ := mul_le_mul_of_nonneg_left hp.1 (show 0 ≤ M by linarith)
  have h₂ := mul_le_mul_of_nonneg_left hp.2 (show 0 ≤ M by linarith)
  have h₃ : M/8 ≤ (⌊M*p.1⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one (M*p.1)]
  refine ⟨?_,h₃,(Nat.floor_le (by linarith : 0 ≤ M*p.1)).trans (by linarith)⟩
  exact_mod_cast (show (1:ℝ) ≤ (⌊M*p.1⌋₊:ℝ) by linarith)

lemma mark_variance_eq (a : Fin (d-1)) (hp : p ∈ zone) (hM : 8 ≤ M) :
    markVariance (timeMark a M p) = varianceRatio d (height a) * ⌊M*p.1⌋₊ *
      (d+(⌊M*p.1⌋₊:ℝ)) := by
  simp only [markVariance,timeMark,Nat.sub_add_cancel (width_range hp hM).1,
    rowVariance_factor,height]

lemma mark_variance_range (a : Fin (d-1)) (hp : p ∈ zone) (hM : 8 ≤ M) (hd : (d:ℝ) ≤ M) :
    varianceRatio d (height a) * M^2/64 ≤ markVariance (timeMark a M p) ∧
    markVariance (timeMark a M p) ≤ 20*varianceRatio d (height a)*M^2 := by
  have ha := a.isLt
  have hg := varianceRatio_pos (by omega : 2 ≤ d) (by unfold height;omega)
    (by unfold height;omega : height a < d)
  obtain ⟨_,hl,hu⟩ := width_range hp hM
  rw [mark_variance_eq a hp hM]
  constructor
  · convert mul_le_mul (mul_le_mul_of_nonneg_left hl hg.le)
      (hl.trans (le_add_of_nonneg_left (Nat.cast_nonneg d))) (by linarith : 0 ≤ M/8)
      (by positivity) using 1
    ring
  · convert mul_le_mul (mul_le_mul_of_nonneg_left hu hg.le) (add_le_add hd hu)
      (by positivity) (by positivity) using 1
    ring

lemma mark_radius_range (a : Fin (d-1)) (hp : p ∈ zone) (hM : 8 ≤ M) (hd : (d:ℝ) ≤ M) :
    M*(1+|p.2|)/32 ≤ markRadius (timeMark a M p) ∧
    markRadius (timeMark a M p) ≤ 3*M*(1+|p.2|) := by
  have ha := a.isLt
  have ha' : ((a.val+1:ℕ):ℝ) ≤ M := (Nat.cast_le.mpr (show a.val+1 ≤ d by omega)).trans hd
  obtain ⟨hf,hl,hu⟩ := width_range hp hM
  let e := Scatter.RectangleModule.halfWidth (a.val+1) (⌊M*p.1⌋₊)
  have el : M/16 ≤ e := by unfold e Scatter.RectangleModule.halfWidth; linarith [Nat.cast_nonneg (α := ℝ) (a.val+1)]
  have eu : e ≤ 3*M := by unfold e Scatter.RectangleModule.halfWidth; linarith
  let r := markRadius (timeMark a M p)
  have hr : 0 ≤ r := zero_le_one.trans (mark_radius_ge _)
  have he : r^2 = (M*|p.2|)^2+e^2 := by
    simp only [r,mark_radius_sq,markDenom,timeMark,rowDenom,Nat.sub_add_cancel hf,mul_pow,sq_abs,e]
  have hm : 0 ≤ M := by linarith
  have hv : 0 ≤ M*|p.2| := by positivity
  have hl' : e ≤ r := le_of_sq_le_sq (by linarith [sq_nonneg (M*|p.2|)]) hr
  have hv' : M*|p.2| ≤ r := le_of_sq_le_sq (by linarith [sq_nonneg e]) hr
  have hu' : r ≤ M*|p.2|+e := le_of_sq_le_sq
    (by nlinarith [mul_nonneg hv (show 0 ≤ e by linarith)]) (by linarith)
  change _ ≤ r ∧ r ≤ _
  constructor <;> linarith

end Kpz.Profile.Gauge.Shear
