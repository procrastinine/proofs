import Kpz.ModeExclusion.PulseJoint

/-!
# Sampled time errors on spin tests

The weighted estimate applies to the cut of any unitary multiplier,
including a spin interval and an auxiliary register. It compares
their images in the physical Hilbert space on the same sample space.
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

omit [IsMarkovKernel κ] in
lemma angular_average (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    (hm : Measurable (Function.uncurry F)) (hu : ∀ p x, ‖F p x‖ = 1)
    (J : JointRows hS q Q κ) (N t : ℝ) (p : ℝ × Ω) :
    (∫ s, Gauge.cutDensity (J.dynamics N 0 t)
      (fun p => sampleProduct (F p) s) p ∂sampleLaw r ν) =
        2*deviation (J.dynamics N 0 (-t) * meanProduct r ν F) p := by
  let z := J.dynamics N 0 (-t) p
  let y := J.dynamics N 0 t p
  have hz : ‖z‖ = 1 := (moving_unimodular J _ _ _).unit _
  have he : z*y = 1 := by
    rw [show z*y=(J.dynamics N 0 (-t)*J.dynamics N 0 t) p by rfl,dynamics_add]
    simp [JointRows.dynamics]
  let M (s : Sample X) := sampleProduct (F p) s
  have hi : Integrable M (sampleLaw r ν) :=
    (integrable_const (1:ℝ)).mono'
      (measurable_sampleProduct (hm.comp measurable_prodMk_left)).aestronglyMeasurable
      (.of_forall fun s => (norm_sampleProduct (hu p) s).le)
  have h₁ (s) : ‖y-M s‖^2 = 2*(1-(z*M s).re) := by
    have hw : ‖z*M s‖ = 1 := by rw [norm_mul,hz,one_mul]; exact norm_sampleProduct (hu p) _
    have h₂ := unit_square _ hw
    rw [←he,←mul_sub,norm_mul,hz,one_mul] at h₂
    exact h₂
  change (∫ s, ‖y-M s‖^2 / Dk p.1^2 ∂sampleLaw r ν) =
    2 * ((1-(z*(∫ s, M s ∂sampleLaw r ν)).re)/Dk p.1^2)
  simp_rw [h₁]
  have hrs : Integrable (fun a => (z * M a).re) (sampleLaw r ν) := (hi.const_mul z).re
  have het : (∫ a, (z * M a).re ∂sampleLaw r ν) = (∫ a, z * M a ∂sampleLaw r ν).re :=
    integral_re (hi.const_mul z)
  rw [integral_div,integral_const_mul,integral_sub (integrable_const _) hrs,
    integral_const,probReal_univ,one_smul,het,integral_const_mul,mul_div_assoc]

def Collection.motion (L : Collection X S) (N t : ℝ) (z : Hs d) (b : Sample X) :=
  ‖Kpz.Setting.U (N^3*t) z - L.transform (rows b.1 b.2) z‖^2

omit [IsMarkovKernel κ] in
theorem sampled_error (hJ : J.Physical) (hz : CutSignal J.spectrum c z h)
    (idx : X → RowIndex d × Bool) (v₀ : X → ℝ) (active : Set X)
    (hm : Measurable (Function.uncurry (J.field active idx v₀)))
    (hi : Integrable (fun b : Sample X × ℝ × Ω => Gauge.cutDensity (J.dynamics N 0 t)
      (fun p => sampleProduct (J.field active idx v₀ p) b.1) b.2)
        ((sampleLaw r ν).prod (brillouin ⊗ₘ κ)))
    (hn : 0 < N) (m j : ℕ) :
    (∫ b, (selected hS idx v₀ active).motion N t (spread (m*j) z) b ∂sampleLaw r ν) ≤
      4*‖c‖^2*(2*N^2*weightedCost κ N (meshWeight m j)
        (J.dynamics N 0 (-t) * meanProduct r ν (J.field active idx v₀))) := by
  let G (s : Sample X) := Gauge.cutDensity (J.dynamics N 0 t)
    (fun p => sampleProduct (J.field active idx v₀ p) s)
  have hG : Integrable (Function.uncurry G) ((sampleLaw r ν).prod (brillouin ⊗ₘ κ)) := hi
  obtain ⟨he,he'⟩ := joint_average hG
    (.of_forall (angular_average r ν hm (J.field_unit _ _ _) J N t)) hn m j
  rw [←he',←integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun b => sq_nonneg _) (he.const_mul _) ?_
  filter_upwards [hG.prod_right_ae] with b hb
  exact hz.smoothed (diagonal_physical hJ N t) (diagonal_sample J idx v₀ active b)
    ((swapBond d).shComm_U _) ((selected hS idx v₀ active).valid_word (rows b.1 b.2)).shifts hb m j

end Kpz.ModeExclusion.Quantum
