import Kpz.ModeExclusion.PulseObservables

/-!
# The joint average over the spectral points and the signed list

The cosine weights are bounded by one, so the same integrability
proof as for the unweighted current justifies the interchange.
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

def meshPrice (κ : Kernel ℝ Ω) (m j : ℕ)
    (g : Sample X → ℝ × Ω → ℝ) (s : Sample X) :=
  ∫ p, meshWeight m j p.1*g s p ∂brillouin ⊗ₘ κ

omit [IsMarkovKernel κ] in
theorem joint_average {g : Sample X → ℝ × Ω → ℝ}
    (hi : Integrable (Function.uncurry g) ((sampleLaw r ν).prod (brillouin ⊗ₘ κ)))
    {b : ℝ} (ha : ∀ᵐ p ∂brillouin ⊗ₘ κ, (∫ s, g s p ∂sampleLaw r ν) = b*deviation f p)
    (hn : 0 < N) (m j : ℕ) :
    Integrable (meshPrice κ m j g) (sampleLaw r ν) ∧
    (∫ s, meshPrice κ m j g s ∂sampleLaw r ν) =
      b*N^2*weightedCost κ N (meshWeight m j) f := by
  let W := fun p : Sample X × ℝ × Ω => meshWeight m j p.2.1*g p.1 p.2
  have hm : Measurable (fun p : Sample X × ℝ × Ω => meshWeight m j p.2.1) :=
    (mesh_measurable m j).comp (measurable_fst.comp measurable_snd)
  have hw : Integrable W ((sampleLaw r ν).prod (brillouin ⊗ₘ κ)) := by
    refine hi.norm.mono' (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable)
      (.of_forall fun p => ?_)
    rw [norm_mul,Real.norm_of_nonneg (mesh_nonneg _ _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (mesh_le _ _ _)
  refine ⟨hw.integral_prod_left,?_⟩
  unfold meshPrice
  rw [←integral_prod _ hw,integral_prod_symm _ hw,weightedCost,mul_assoc,mul_div_cancel₀ _ (sq_pos_of_pos hn).ne',
    ←integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ha] with p hp
  change (∫ s, meshWeight m j p.1*g s p ∂sampleLaw r ν) = _
  rw [integral_const_mul,hp,mul_left_comm]

omit [IsMarkovKernel κ] in
theorem product_average (hr : RowBound N H κ F) (hn : 0 < N)
    (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν] (m j : ℕ) :
    Integrable (meshPrice κ m j (productCost F)) (sampleLaw r ν) ∧
    (∫ s, meshPrice κ m j (productCost F) s ∂sampleLaw r ν) =
      N^2*weightedCost κ N (meshWeight m j) (meanProduct r ν F) := by
  simpa only [one_mul] using joint_average (b:=1) (f:=meanProduct r ν F)
    (hr.joint_integrable r ν) (.of_forall fun p => by
      rw [one_mul]; exact expected_cost hr.measurable hr.unit r ν p) hn m j

omit [MeasurableSpace X] [IsMarkovKernel κ] in
theorem sample_grid (J : JointRows hS (S.V.T i) Q κ)
    (idx : X → RowIndex d × Bool) (v₀ : X → ℝ) (active : Set X) (b : Sample X) (m j : ℕ) :
    ‖spread (m*j) ((selected hS idx v₀ active).spin (rows b.1 b.2) i)‖^2 ≤
      2*S.V.cT * meshPrice κ m j (productCost (J.field active idx v₀)) b := by
  have hgrid := (sample_signal J idx v₀ active b).grid m j
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt S.cV_pos.le] at hgrid
  have he : productCost (J.field active idx v₀) b =
      deviation (fun p => sampleProduct (J.field active idx v₀ p) b) := by
    funext p
    rw [productCost,deviation,unit_square _ (norm_sampleProduct (J.field_unit _ _ _ p) b)]
    ring
  rw [meshPrice,he]
  exact hgrid

end Kpz.ModeExclusion.Quantum
