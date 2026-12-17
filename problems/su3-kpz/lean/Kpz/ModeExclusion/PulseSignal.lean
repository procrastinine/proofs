import Kpz.ModeExclusion.PulseStride

/-!
# A common spectral estimate for a register cut and a spin interval

For both tests the spatial difference is a difference of unitary
images of one local spin. The coefficient therefore needs at most
one inverse spatial difference. Multiplying by the sampled time
error then gives the same weighted variance for both tests.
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
    {T R : Hs d →L[ℂ] Hs d}

structure CutSignal (D : ChargeSpectrum Q κ) (c : ℂ) (z : Hs d) (f : ℝ × Ω → ℂ) : Prop where
  mem : z ∈ D.space
  unit : ∀ p, ‖f p‖ = 1
  coefficient : ∀ᵐ p ∂brillouin ⊗ₘ κ,
    (1-Abel.phase p.1)*D.coefficient z p = c*(1-f p)

omit [IsMarkovKernel κ] in
lemma cut_signal (hz : z ∈ H0)
    (hw : w ∈ D.space)
    (he : c • (qv Q 0 - w) = z - Sh (-1) z)
    (hf : ∀ᵐ p ∂brillouin ⊗ₘ κ, D.coefficient w p = f p)
    (hu : ∀ p, ‖f p‖ = 1) : CutSignal D c z f := by
  have hx := D.space.smul_mem c hw
  have hy := D.space.smul_mem c D.charge
  rw [smul_sub] at he
  refine ⟨ChargeSpectrum.gradient_mem hx hy hz he,hu,?_⟩
  have hb : ∀ᵐ p ∂brillouin ⊗ₘ κ, D.coefficient (c • w) p = c*f p := by
    rw [map_smul]
    filter_upwards [hf,Lp.coeFn_smul c (D.coefficient w)] with p hp hc
    rw [hc,Pi.smul_apply,hp,smul_eq_mul]
  have hq : ∀ᵐ p ∂brillouin ⊗ₘ κ, D.coefficient (c • qv Q 0) p = c := by
    rw [map_smul]
    filter_upwards [D.normalized,Lp.coeFn_smul c (D.coefficient (qv Q 0))] with p hp hc
    rw [hc,Pi.smul_apply,smul_eq_mul,D.coefficient_of_mem D.charge,hp,mul_one]
  filter_upwards [ChargeSpectrum.gradient_value hx hy hz he hb hq] with p hp
  exact hp.symm.trans (by ring)

omit [IsMarkovKernel κ] in
theorem diagonal_signal (h : Diagonal D T f) (hu : ∀ p, ‖f p‖ = 1)
    (hz : z ∈ H0) (hq : qv q 0 = c • qv Q 0)
    (he : qv q 0 - T (qv q 0) = z - Sh (-1) z) :
    CutSignal D c z f := by
  rw [hq,map_smul,←smul_sub] at he
  apply cut_signal hz (h.stable _ D.charge) he _ hu
  rw [D.coefficient_of_mem (h.stable _ D.charge)]
  exact h.charge_value

namespace CutSignal

variable (h : CutSignal D c z f)
include h

omit [IsMarkovKernel κ] in
theorem cost :
    (fun p => ‖D.coefficient z p‖^2) =ᵐ[brillouin ⊗ₘ κ]
      fun p => 2*‖c‖^2*deviation f p := by
  have hd := Measure.ae_compProd_of_ae_fst κ
    (measurableSet_lt measurable_const Dk_continuous.measurable) ae_brillouin_Dk
  filter_upwards [hd,h.coefficient] with p hp he
  have hv := congrArg (fun x : ℂ => ‖x‖^2) he
  rw [norm_mul,norm_mul,mul_pow,mul_pow,Abel.phase_gap,unit_square _ (h.unit p)] at hv
  simp only [deviation,←mul_div_assoc]
  rw [eq_div_iff (sq_pos_of_pos hp).ne']
  linarith only [hv]

omit [IsMarkovKernel κ] in
theorem grid (m j : ℕ) :
    ‖spread (m*j) z‖^2 ≤ 2*‖c‖^2 *
      ∫ p, meshWeight m j p.1 * deviation f p ∂brillouin ⊗ₘ κ := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (mesh_norm m j z) 2).trans_eq ?_
  rw [mesh_square h.mem,←integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h.cost] with p hp
  rw [hp]
  ring

end CutSignal
end Kpz.ModeExclusion.Quantum
