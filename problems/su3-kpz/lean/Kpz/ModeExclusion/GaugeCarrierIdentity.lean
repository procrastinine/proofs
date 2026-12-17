import Kpz.ModeExclusion.GaugeCarrierLoss

/-!
# The matrix entry as a second difference of three space-time costs
-/

noncomputable section
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Shear
open Scatter Scatter.Cell Cut Contact Contact.Scales Optical

variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {N x t Z : ℝ} {G : ℝ → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]

open Kpz.Profile.UniformColour.Certificate.Clock

omit [IsMarkovKernel κ] in
lemma chord_eq (J : JointRows hS q Q κ) (N Z : ℝ) :
    chord (Ω:=Ω) N Z = fun w => 2 * loss J N Z 0 w := by
  funext w
  have he : Abel.phase (Z*N^2*w.1) = Angle.unit (-(Z*N^2*w.1)) := by
    rw [unit_abel,neg_neg]
  simp only [chord,cutDensity,offset,Pi.one_apply,he,Jet.chord_one_sq,cos_neg,loss,
    zero_mul,zero_add,mul_div_assoc]

omit [IsMarkovKernel κ] in
lemma time_eq (J : JointRows hS q Q κ) (N s : ℝ) :
    cutDensity (signalPhase (movingTarget J N s)) 1 = fun w => 2 * loss J N (4*s) 1 w := by
  funext w
  simp only [cutDensity,signalPhase,Pi.one_apply,Jet.chord_one_sq,loss,movingTarget,
    one_mul,mul_div_assoc]

omit [IsMarkovKernel κ] in
lemma carrier_eq (J : JointRows hS q Q κ) (N Z x : ℝ) :
    carrier J N Z x = fun w =>
      loss J N (x+Z) 1 w + loss J N (x-Z) 1 w - 2 * loss J N x 1 w := by
  funext w
  let a := N^3*J.ω w + x*N^2*w.1
  let b := Z*N^2*w.1
  have hp : N^3*J.ω w + (x+Z)*N^2*w.1 = a+b := by unfold a b; ring
  have hm : N^3*J.ω w + (x-Z)*N^2*w.1 = a-b := by unfold a b; ring
  simp only [carrier,chord_eq J,loss,one_mul,zero_mul,zero_add,hp,hm,
    cos_add a b,cos_sub a b]
  unfold a b
  ring

theorem matrixEntry_eq (J : JointRows hS q Q κ)
    (hd : 2 ≤ d) (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (N Z x : ℝ) :
    matrixEntry J N Z x =
      phaseMean q N (x+Z) 1 + phaseMean q N (x-Z) 1 - 2 * phaseMean q N x 1 := by
  have h (y : ℝ) := loss_integral J hd hh h₀ ht N y 1
  have hi : Integrable (fun w => loss J N (x+Z) 1 w + loss J N (x-Z) 1 w)
      (brillouin ⊗ₘ κ) := (h (x+Z)).1.add (h (x-Z)).1
  rw [matrixEntry,carrier_eq,integral_sub hi ((h x).1.const_mul 2),
    integral_add (h (x+Z)).1 (h (x-Z)).1,integral_const_mul,sub_div,add_div,mul_div_assoc,
    (h (x+Z)).2,(h (x-Z)).2,(h x).2]

end Kpz.Profile.Gauge.Shear
