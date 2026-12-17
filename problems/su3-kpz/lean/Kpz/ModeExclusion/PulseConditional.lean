import Kpz.ModeExclusion.PulseSubdivision
import Kpz.Profile.SharpWindow

/-!
# Conditional losses averaged on a consecutive grid

The spin term uses the wave bound at time τtN³. Averaging the
conditional loss over k therefore costs the exact mass of the mesh,
including the fine spacing within each coarse cell.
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
variable [MeasurableSpace X] {r : ℝ≥0} {ν : Measure X} [IsProbabilityMeasure ν]
    {F : ℝ × Ω → X → ℂ} {m j : ℕ}

set_option maxHeartbeats 400000 in
theorem mesh_cost_upper {g : ℝ × Ω → ℝ} {U : ℝ}
    (hm : Measurable g) (hp : ∀ p, 0 ≤ g p)
    (ha : ∀ᵐ k ∂brillouin, Integrable (fun z => g (k,z)) (κ k) ∧
      (∫ z, g (k,z) ∂κ k) ≤ U*Dk k^2) (m : ℕ) :
    let A := fun p => meshWeight m 1 p.1 * (g p / Dk p.1^2)
    Integrable A (brillouin ⊗ₘ κ) ∧ (∫ p, A p ∂brillouin ⊗ₘ κ) ≤ U*(m:ℝ)⁻¹ := by
  intro A
  have hA : Measurable A := ((mesh_measurable m 1).comp measurable_fst).mul
    (hm.div ((Dk_continuous.measurable.comp measurable_fst).pow_const 2))
  have h₀ (p) : 0 ≤ A p := mul_nonneg (mesh_nonneg _ _ _) (div_nonneg (hp p) (sq_nonneg _))
  let B (k) := ∫ z, A (k,z) ∂κ k
  have hB : ∀ᵐ k ∂brillouin, ‖B k‖ ≤ U*meshWeight m 1 k := by
    filter_upwards [ha,ae_brillouin_Dk] with k hk hD
    rw [Real.norm_of_nonneg (integral_nonneg fun z => h₀ (k,z))]
    simp only [A,integral_const_mul,integral_div]
    rw [mul_comm U]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr hk.2) (mesh_nonneg _ _ _)
  have hi : Integrable (meshWeight m 1) brillouin :=
    (integrable_const (1:ℝ)).mono' (mesh_measurable m 1).aestronglyMeasurable
      (.of_forall fun k => by rw [Real.norm_of_nonneg (mesh_nonneg _ _ _)];exact mesh_le _ _ _)
  have hb : Integrable B brillouin := (hi.const_mul U).mono'
    hA.stronglyMeasurable.integral_kernel_prod_right.aestronglyMeasurable hB
  have hI : Integrable A (brillouin ⊗ₘ κ) := by
    refine (Measure.integrable_compProd_iff hA.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [ha] with k hk
      exact (hk.1.div_const (Dk k^2)).const_mul (meshWeight m 1 k)
    simp_rw [Real.norm_of_nonneg (h₀ _)]
    exact hb
  refine ⟨hI,?_⟩
  rw [Measure.integral_compProd hI,←mesh_integral,←integral_const_mul]
  exact integral_mono_ae hb (hi.const_mul U) (hB.mono fun k hk => (le_abs_self _).trans hk)

variable {k R : ℝ} {τ : ℝ≥0}

omit [IsMarkovKernel κ] in
lemma shorter_wave (hk : J.Regular k) (hm : |k| ≤ π) (hh : qᴴ = q)
    (hq : q ≠ 0) (ht : trace q = 0) (hr : 0 < R) (he : R^3 = τ*t*N^3)
    (hw : ∀ p, wave q R p ≤ A) :
    (∫ z, 1-cos (τ*t*(N^3*J.ω (k,z))) ∂κ k) ≤ R^4*A*Dk k^2 := by
  have hω : Measurable (fun z => J.ω (k,z)) := J.frequency.comp measurable_prodMk_left
  have h := phase_conditioned hh hq ht N 0 (τ*t) k
  rw [←hk.2.1,integral_map hω.aemeasurable (by fun_prop),←he] at h
  simp only [zero_mul,zero_add,cos_zero,one_mul] at h
  rw [h]
  change departure q k (R^3) ≤ _
  let p := k*R^2
  have he' : p/R^2 = k := mul_div_cancel_right₀ _ (by positivity)
  have hp : |p| ≤ π * R^2 := by unfold p;rw [abs_mul,abs_of_pos (by positivity : 0 < R^2)]; exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)
  have h₁ := departure_currentWave S.two_le hh hq ht hr p
  have hew : wave q R p = currentWave q R p := ite_eq_left hp
  rw [he',←hew] at h₁
  rw [h₁,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw p) (by positivity)) (sq_nonneg _)

end Kpz.ModeExclusion.Quantum
