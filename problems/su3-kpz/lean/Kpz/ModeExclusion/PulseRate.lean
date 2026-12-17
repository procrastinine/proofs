import Kpz.ModeExclusion.PulseConditional

/-!
# A second moment at a thinned Poisson rate

The spectral error at a shorter time is multiplied by a coarse mesh,
whereas the physical wave and the attenuation use every point of the
averaging interval. The bound survives refinement of the lattice at
fixed mesh and fixed attenuation window.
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

open JointRows

variable {R : ℝ} {τ : ℝ≥0} {Z : ℝ × Ω → PhaseState}

def shortLoss (J : JointRows hS q Q κ) (N t : ℝ) (τ r : ℝ≥0)
    (ν : Measure X) (F : ℝ × Ω → X → ℂ) (p : ℝ × Ω) :=
  (τ:ℝ) * poissonLoss r ν (F p) + 2*(1-cos (τ*t*(N^3*J.ω p)))

lemma loss_integral (hh : qᴴ = q) (hq : q ≠ 0) (ht : trace q = 0)
    (hc : Constants d B L H) (hb : UniformBounds C d B)
    (hm : 4 ≤ ε*N) (hn : 1 ≤ N)
    (hf : Measurable (Function.uncurry F)) (hu : ∀ p x, ‖F p x‖ = 1)
    (he : ∀ p, poissonLoss r ν (F p) ≤
      |(0:ℝ)| * N^2 * J.damping C 0 (ε*N) p + |t| * N^3 * J.damping C 1 (ε*N) p)
    (hr : 0 < R) (ht' : R^3 = τ*t*N^3) (hw : ∀ p, wave q R p ≤ A) :
    ∀ᵐ k ∂brillouin, Integrable (fun z => shortLoss J N t τ r ν F (k,z)) (κ k) ∧
      (∫ z, shortLoss J N t τ r ν F (k,z) ∂κ k) ≤
        (τ*(H*|t| *N^4*ε)+2*R^4*A)*Dk k^2 := by
  filter_upwards [J.regular_ae hh ht hq,ae_brillouin] with k hk hm'
  obtain ⟨hi,hi'⟩ := time_loss hk.1 hb hc hm hn hf hu he
  have hω : Measurable (fun z => J.ω (k,z)) := J.frequency.comp measurable_prodMk_left
  have ht₁ := shorter_wave hk hm'.2 hh hq ht hr ht' hw
  have ht₂ : Integrable (fun z => 1-cos (τ*t*(N^3*J.ω (k,z)))) (κ k) :=
    (integrable_const _).sub (cosine_integrable (by fun_prop))
  have hg := (hi.const_mul (τ:ℝ)).add (ht₂.const_mul (2:ℝ))
  refine ⟨hg,?_⟩
  rw [show (fun z => shortLoss J N t τ r ν F (k,z)) =
    (fun z => (τ:ℝ)*poissonLoss r ν (F (k,z))) +
    (fun z => 2*(1-cos (τ*t*(N^3*J.ω (k,z))))) by rfl,
    integral_add' (hi.const_mul _) (ht₂.const_mul _),integral_const_mul,integral_const_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hi' τ.coe_nonneg)
    (mul_le_mul_of_nonneg_left ht₁ (by norm_num : (0:ℝ) ≤ 2))).trans_eq (by ring)

theorem thinned_cost (hh : qᴴ = q) (hq : q ≠ 0) (ht : trace q = 0)
    (hc : Constants d B L H) (hb : UniformBounds C d B)
    (hm : 4 ≤ ε*N) (hn : 1 ≤ N)
    (hf : Measurable (Function.uncurry F)) (hu : ∀ p x, ‖F p x‖ = 1)
    (he : ∀ p, poissonLoss r ν (F p) ≤
      |(0:ℝ)| * N^2 * J.damping C 0 (ε*N) p + |t| * N^3 * J.damping C 1 (ε*N) p)
    (hp : PhaseCoordinates r ν κ F (J.coordinates C (ε*N) N r ν F) 0 t)
    (hz : ∀ p, (Z p).1 = J.ω p ∧ (Z p).2.2.1 = N^3*J.band C 1 (ε*N) p ∧ 0 ≤ (Z p).2.2.2)
    (hi : Integrable (deviation f) (brillouin ⊗ₘ κ))
    (heq : relativeCost Z N 0 (τ*t) =ᵐ[brillouin ⊗ₘ κ] deviation f)
    (hr : 0 < R) (ht' : R^3 = τ*t*N^3) (hw : ∀ p, wave q R p ≤ A) (m j : ℕ) :
    weightedCost κ N (meshWeight (m*j) 1) (meanProduct (τ*r) ν F) ≤
      (τ*(H*|t| *N^4*ε)+2*R^4*A)*((m*j:ℕ):ℝ)⁻¹/N^2 +
      4*weightedCost κ N (meshWeight m j) f := by
  let G := shortLoss J N t τ r ν F
  have hg₀ (p) : 0 ≤ G p :=
    add_nonneg (mul_nonneg τ.coe_nonneg (poissonLoss_nonneg r ν (hu p)))
      (mul_nonneg (by norm_num) (sub_nonneg.mpr (cos_le_one _)))
  have hg : Measurable G :=
    (measurable_const.mul hp.1.snd.snd.snd).add
      (measurable_const.mul (measurable_const.sub (measurable_const.mul
        (measurable_const.mul J.frequency)).cos))
  obtain ⟨hg',hB⟩ := mesh_cost_upper hg hg₀ (loss_integral hh hq ht hc hb hm hn hf hu he hr ht' hw) (m*j)
  have hs := phase_thin hf hu hp hz τ
  have hi' := (mesh_mul_integrable hi m j).const_mul (4:ℝ)
  unfold weightedCost
  rw [←mul_div_assoc,←add_div,←integral_const_mul]
  refine div_le_div_of_nonneg_right (le_trans ?_ (add_le_add_left hB _)) (sq_nonneg _)
  rw [←integral_add hg' hi']
  refine integral_mono_of_nonneg (.of_forall fun p => ?_) (hg'.add hi') ?_
  · exact mul_nonneg (mesh_nonneg _ _ _) (div_nonneg (sub_nonneg.mpr
      ((Complex.re_le_norm _).trans (meanProduct_bound _ _ hu p))) (sq_nonneg _))
  filter_upwards [hs,heq] with p h₁ h₂
  rw [←h₂,relativeCost,deviation]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₁ (sq_nonneg _))
    (mesh_nonneg _ _ _)).trans ?_
  change meshWeight (m*j) 1 p.1 * ((G p+4*errorAngle N 0 (τ*t) p.1 (Z p))/Dk p.1^2) ≤ _
  rw [add_div,mul_add]
  refine add_le_add le_rfl ?_
  rw [mul_div_assoc,mul_left_comm]
  have ha : 0 ≤ errorAngle N 0 (τ*t) p.1 (Z p) := (angle_bounds (a:=chargeAngle N 0 (τ*t) p.1 (Z p))
    (b:=bandAngle 0 (τ*t) (Z p)) (hz p).2.2).1
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mesh_refined _ _ _) (div_nonneg ha (sq_nonneg _))) (by norm_num)

end Kpz.ModeExclusion.Quantum
