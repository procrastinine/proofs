import Kpz.ModeExclusion.PulseSignal

/-!
# Action of two time multipliers on a smoothed cut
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

omit [IsMarkovKernel κ] in
lemma diagonal_value (hz : z ∈ D.space) (hf : Diagonal D T f) :
    ∀ᵐ p ∂brillouin ⊗ₘ κ, D.coefficient (T z) p = f p * D.coefficient z p := by
  rw [D.coefficient_of_mem (hf.stable _ hz),D.coefficient_of_mem hz]
  exact hf.action ⟨z,hz⟩

omit [IsMarkovKernel κ] in
theorem CutSignal.disturbance (hz : CutSignal D c z h)
    (hf : Diagonal D T f) (hg : Diagonal D R g) :
    ∀ᵐ p ∂brillouin ⊗ₘ κ, ‖D.coefficient (T z-R z) p‖^2 ≤
      4*‖c‖^2*Gauge.cutDensity f g p := by
  rw [map_sub]
  filter_upwards [hz.cost,diagonal_value hz.mem hf,diagonal_value hz.mem hg,
    Lp.coeFn_sub (D.coefficient (T z)) (D.coefficient (R z))] with p hp h₁ h₂ hs
  rw [hs,Pi.sub_apply,h₁,h₂,←sub_mul,norm_mul,mul_pow,hp,deviation,Gauge.cutDensity]
  have he : (1-(h p).re)/Dk p.1^2 ≤ 2/Dk p.1^2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    linarith only [(abs_le.mp (Complex.abs_re_le_norm (h p))).1,hz.unit p]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (show 0 ≤ 2*‖c‖^2 by positivity)) (sq_nonneg _)).trans_eq (by ring)

omit [IsMarkovKernel κ] in
theorem CutSignal.smoothed (hz : CutSignal D c z h)
    (hf : Diagonal D T f) (hg : Diagonal D R g)
    (hs : ShComm T) (hr : ShComm R)
    (hi : Integrable (Gauge.cutDensity f g) (brillouin ⊗ₘ κ)) (m j : ℕ) :
    ‖T (spread (m*j) z) - R (spread (m*j) z)‖^2 ≤ 4*‖c‖^2 *
      ∫ p, meshWeight m j p.1 * Gauge.cutDensity f g p ∂brillouin ⊗ₘ κ := by
  rw [spread_equivariant hs,spread_equivariant hr,←spread_sub,←integral_const_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) (mesh_norm m j _) 2).trans ?_
  rw [mesh_square (D.space.sub_mem (hf.stable _ hz.mem) (hg.stable _ hz.mem))]
  refine integral_mono_of_nonneg
    (.of_forall fun p => mul_nonneg (mesh_nonneg _ _ _) (sq_nonneg _))
    ((mesh_mul_integrable hi m j).const_mul _) ?_
  filter_upwards [hz.disturbance hf hg] with p hp
  exact (mul_le_mul_of_nonneg_left hp (mesh_nonneg _ _ _)).trans_eq (by ring)

end Kpz.ModeExclusion.Quantum

