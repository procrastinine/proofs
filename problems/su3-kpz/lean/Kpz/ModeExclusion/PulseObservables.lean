import Kpz.ModeExclusion.PulseDiagonal

/-!
# The two spin observables needed in the scalar martingale

A block spin ending at zero is the cut of a spatial translate.
The spin of the auxiliary register is the cut of its rectangular
row. Both carry the same normalization on a generator.
-/
noncomputable section

open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.Profile.Gauge
open scoped ProbabilityTheory NNReal ComplexConjugate

open scoped InnerProductSpace
open Finset
namespace Kpz.ModeExclusion.Quantum

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
    {f g : ℝ × Ω → ℂ} {N x y t a : ℝ}
variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η K H L δ u v A : ℝ}
  {C : Cutoff} {B : ℝ} {hb : UniformBounds C d B}
  {J : JointRows hS q Q κ}
variable {D : ChargeSpectrum Q κ} {w z : Hs d} {c : ℂ}
    {T R : Hs d →L[ℂ] Hs d} {h : ℝ × Ω → ℂ}
open Poisson
variable {X : Type} {i : Fin n} {idx : X → RowIndex d × Bool}
    {v₀ : X → ℝ} {active : Set X}

open RectangleModule

def sitePulse (q : Matrix (Fin d) (Fin d) ℂ) (m : ℕ) :=
  ∑ i ∈ range m, qv q (-(i:ℤ))

lemma sitePulse_gradient (q : Matrix (Fin d) (Fin d) ℂ) (m : ℕ) :
    qv q 0 - Sh (-(m:ℤ)) (qv q 0) = sitePulse q m - Sh (-1) (sitePulse q m) := by
  simp only [sitePulse,map_sum,Sh_qv,zero_add,←sum_sub_distrib]
  have ht (i : ℕ) : -(i:ℤ)+-1 = -((i+1:ℕ):ℤ) := by omega
  simp_rw [ht]
  simpa using (sum_range_sub' (fun i => qv q (-(i:ℤ))) m).symm

omit [IsMarkovKernel κ] in
theorem interval_signal (J : JointRows hS (S.V.T i) Q κ) (m : ℕ) :
    CutSignal J.spectrum ((Real.sqrt S.V.cT:ℝ):ℂ)
      (sitePulse (S.V.T i) m) (fun p => Kpz.Fibre.ph p.1 (-(m:ℤ))) := by
  refine cut_signal (H0.sum_mem (fun _ _ => qv_mem_H0 (S.V.trace_T i) _))
    (J.spectrum.shifted m) ?_ ?_ (fun _ => Kpz.Fibre.norm_ph _ _)
  · rw [←sitePulse_gradient,normalized_spin J,map_smul,smul_sub]
  · rw [J.spectrum.coefficient_of_mem (J.spectrum.shifted m)]
    exact J.spectrum.shifted_value m

omit [IsMarkovKernel κ] in
theorem register_signal (J : JointRows hS (S.V.T i) Q κ)
    {a s : ℕ} (ha : a < d) (ha₁ : 1 ≤ a) (hs : 1 ≤ s) :
    ∃ F, CutSignal J.spectrum ((Real.sqrt S.V.cT:ℝ):ℂ)
      (spinCut hS (exteriorRectangle ha.le s) ha.le ha₁ 0 i) F := by
  cases a with
  | zero => omega
  | succ a =>
    cases s with
    | zero => omega
    | succ s =>
      let I : RowIndex d := (⟨a,by omega⟩,s)
      let R := exteriorRectangle ha.le (s+1)
      have h := spin_rectangle hS R ha ha₁ hs 0
      exact ⟨_,diagonal_signal (J.diagonal I 0) (fun p => J.unit p I 0)
        (h.centered i) (normalized_spin J) (h.gradient i)⟩

end Kpz.ModeExclusion.Quantum

