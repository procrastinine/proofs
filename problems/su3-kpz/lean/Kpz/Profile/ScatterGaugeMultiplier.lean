import Kpz.Profile.ScatterGaugeMarks
import Kpz.Profile.WaveIncrementDensity
import Kpz.Profile.WaveModel

/-!
# Spectral representatives of the centred innovations

Multiplication by the momentum chord turns the coefficient of an
innovation into a polynomial expression in the one-row phase.
The formula uses the same spectral representation as the frequency
and profile limits.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum Kpz.LaxFamily
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut.Contact
open Scatter RectangleModule Optical Innovation Real

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} (J : JointRows hS q Q κ)

def deviation (x : Mark d) (p : ℝ × Ω) :=
  (markVariance x:ℂ)⁻¹ * (momentumFactor (markDenom x) (Abel.phase p.1) *
    (1-J.F p x.1 x.2)) - (1-Abel.phase p.1)

theorem mark_balance (x : Mark d) :
    markVector hS x Q ∈ J.spectrum.space ∧
    ∀ᵐ p ∂brillouin ⊗ₘ κ, deviation J x p =
      (1-Abel.phase p.1) * J.spectrum.coefficient (markVector hS x Q) p := by
  let R := exteriorRectangle (row_height x.1) (x.1.2+1)
  let b := cut R S hS (Nat.succ_pos _) (mark_height x) Q x.2
  let Y := rectangularRows S hS x.1 x.2 (qv Q 0)
  let A := innovation (markDenom x) b
  have hy : Y ∈ J.spectrum.space := (J.diagonal x.1 x.2).stable _ J.spectrum.charge
  have hb : b ∈ H0 := bn_centered _ (R.trace_action_zero (row_height _) J.traceless) _
  have h : qv Q 0 - Y = b - Sh (-1) b := gate_gradient _
    (Innovation.charge R S hS (Nat.succ_pos _) (mark_height x) J.hermitian J.traceless x.2).comm
  have hm := ChargeSpectrum.gradient_mem hy J.spectrum.charge hb h
  have hn : ∀ᵐ p ∂brillouin ⊗ₘ κ, J.spectrum.coefficient Y p = J.F p x.1 x.2 := by
    rw [J.spectrum.coefficient_of_mem hy]
    exact (J.diagonal x.1 x.2).charge_value
  have hv : markVector hS x Q = (markVariance x:ℂ)⁻¹ • A - qv Q 0 := by
    rw [markVector,fluctuation,vector,spectral_real]
    rfl
  rw [hv]
  refine ⟨J.spectrum.space.sub_mem (J.spectrum.space.smul_mem _
    (ChargeSpectrum.innovation_mem _ hm)) J.spectrum.charge,?_⟩
  have h₀ : ∀ᵐ p ∂brillouin ⊗ₘ κ, J.spectrum.coefficient (qv Q 0) p = 1 := by
    rw [J.spectrum.coefficient_of_mem J.spectrum.charge]
    exact J.spectrum.normalized
  have hi := ChargeSpectrum.innovation_balance (F := fun p => J.F p x.1 x.2)
    (markDenom x) hy hb h hn
  let c := (markVariance x:ℂ)⁻¹
  rw [map_sub,map_smul]
  filter_upwards [hi,h₀,Lp.coeFn_sub (c • J.spectrum.coefficient A)
    (J.spectrum.coefficient (qv Q 0)),Lp.coeFn_smul c (J.spectrum.coefficient A)]
    with p hp hq he hs
  rw [he,Pi.sub_apply,hs,Pi.smul_apply,smul_eq_mul,hq,deviation,hp]
  unfold A c
  ring

variable {α : Type} [Fintype α] {D : ChargeSpectrum Q κ} {f : α → ℝ × Ω → ℂ}
  {X : α → Hs d}

lemma linear_balance (c : α → ℂ)
    (h : ∀ i, ∀ᵐ p ∂brillouin ⊗ₘ κ, f i p =
      (1-Abel.phase p.1) * D.coefficient (X i) p) :
    ∀ᵐ p ∂brillouin ⊗ₘ κ, ∑ i, c i * f i p =
      (1-Abel.phase p.1) * D.coefficient (∑ i, c i • X i) p := by
  simp only [map_sum,map_smul]
  have he := Lp.coeFn_fun_finsetSum Finset.univ (fun i => c i • D.coefficient (X i))
  filter_upwards [ae_all_iff.mpr h,he,ae_all_iff.mpr (fun i =>
    Lp.coeFn_smul (c i) (D.coefficient (X i)))] with p hp hp' hs
  rw [hp',Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hs i,Pi.smul_apply,smul_eq_mul,hp]
  ring

variable [IsMarkovKernel κ]

lemma balance_variance {Y : Hs d} {F : ℝ × Ω → ℂ}
    (hx : Y ∈ D.space) (hy : Y ∈ Kf d)
    (he : ∀ᵐ p ∂brillouin ⊗ₘ κ, F p = (1-Abel.phase p.1) * D.coefficient Y p) :
    ∀ᵐ k ∂brillouin, (∫ z, ‖F (k,z)‖^2 ∂κ k) ≤ 4*π*‖Y‖^2*Dk k^2 := by
  have hf := ChargeSpectrum.flat_variance hx (fun m hm => inner_Kf_Sh hy hy (by omega))
  filter_upwards [hf,Measure.ae_ae_of_ae_compProd he] with k h h'
  calc
    _ = ∫ z, ‖D.coefficient Y (k,z)‖^2 * Dk k^2 ∂κ k := by
      refine integral_congr_ae (h'.mono (fun z hz => ?_))
      dsimp only
      rw [hz,norm_mul,mul_pow,Abel.phase_gap,mul_comm]
    _ = _ := integral_mul_const _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg _)

end Kpz.Profile.Cut.Contact
