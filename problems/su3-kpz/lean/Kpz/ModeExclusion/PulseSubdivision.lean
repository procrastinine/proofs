import Kpz.ModeExclusion.PulseSampledError

/-!
# Signed spin words at reduced intensity

Thinning the law at fixed physical time preserves its phase at the
corresponding shorter time. Only the real damping changes. The coarse
momentum mesh controls the relative error term, while a consecutive
average keeps the mass of the damping and spin terms small.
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

lemma mesh_refined (m j : ℕ) (k : ℝ) :
    meshWeight (m*j) 1 k ≤ meshWeight m j k := by
  have hd (l : ℕ) :
      (∑ i ∈ range (l*j), Abel.phase k ^ i) =
        (∑ i ∈ range l, Abel.phase k ^ (i*j)) * (∑ i ∈ range j, Abel.phase k ^ i) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ,add_mul,mul_sum]
      simp [pow_add,mul_sum]
  have he : meshWeight (m*j) 1 k = meshWeight m j k * meshWeight j 1 k := by
    simp only [meshWeight,mul_one,hd,norm_mul,Nat.cast_mul,mul_pow]
    ring
  rw [he]
  exact mul_le_of_le_one_right (mesh_nonneg _ _ _) (mesh_le _ _ _)

lemma angle_thin {a b E E' : ℝ} (he : 0 ≤ E) (he' : 0 ≤ E') :
    1-exp (-E)*cos b ≤ E + 2*(1-cos a) + 4*(1-exp (-E')*cos (a-b)) := by
  have h₁ := (angle_bounds (a:=a) (b:=a-b) (le_refl (0:ℝ))).2.2.2.2
  rw [sub_sub_cancel,neg_zero,exp_zero,one_mul,one_mul] at h₁
  have h₂ := (angle_bounds (a:=a) (b:=b) he').2.2.1
  have h₃ := (abs_le.mp (damped_pointwise b he).2).2
  linarith only [h₁,h₂,h₃]

omit [IsMarkovKernel κ] in
lemma mean_real (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    (hm : Measurable (Function.uncurry F)) (hu : ∀ p x, ‖F p x‖ = 1) (p : ℝ × Ω) :
    (meanProduct r ν F p).re =
      exp (-poissonLoss r ν (F p)) * cos ((r:ℝ) * (∫ u, F p u ∂ν).im) := by
  have hf : Measurable (F p) := hm.comp measurable_prodMk_left
  have hi : Integrable (sampleProduct (F p)) (sampleLaw r ν) :=
    (integrable_const (1:ℝ)).mono' (measurable_sampleProduct hf).aestronglyMeasurable
      (.of_forall fun s => (norm_sampleProduct (hu p) s).le)
  exact ((integral_re hi).symm.trans (poisson_product_real r ν hf (hu p)))

omit [IsMarkovKernel κ] in
theorem phase_thin (hm : Measurable (Function.uncurry F)) (hu : ∀ p x, ‖F p x‖ = 1)
    (hp : PhaseCoordinates r ν κ F (J.coordinates C (ε*N) N r ν F) 0 t)
    {Z : ℝ × Ω → PhaseState}
    (hz : ∀ p, (Z p).1 = J.ω p ∧ (Z p).2.2.1 = N^3*J.band C 1 (ε*N) p ∧ 0 ≤ (Z p).2.2.2)
    (τ : ℝ≥0) :
    ∀ᵐ p ∂brillouin ⊗ₘ κ,
      1-(meanProduct (τ*r) ν F p).re ≤
        (τ:ℝ)*poissonLoss r ν (F p) + 2*(1-cos (τ*t*(N^3*J.ω p))) +
        4*errorAngle N 0 (τ*t) p.1 (Z p) := by
  filter_upwards [hp.2] with p h
  have ha := h.2
  simp only [JointRows.coordinates,zero_mul,zero_add] at ha
  rw [mean_real _ _ hm hu,NNReal.coe_mul,mul_assoc,←ha,←mul_assoc,
    show poissonLoss (τ*r) ν (F p) = (τ:ℝ)*poissonLoss r ν (F p) by
      simp only [poissonLoss,NNReal.coe_mul,mul_assoc]]
  simp only [errorAngle,chargeAngle,bandAngle,zero_mul,zero_add,(hz p).1,(hz p).2.1]
  exact angle_thin (mul_nonneg (by positivity) (poissonLoss_nonneg r ν (hu p))) (hz p).2.2

end Kpz.ModeExclusion.Quantum
