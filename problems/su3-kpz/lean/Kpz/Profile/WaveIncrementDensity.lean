import Kpz.Profile.WaveIncrementFactor
import Kpz.Profile.WaveIncrementGram
import Kpz.Profile.WaveFlat

/-!
# A comparison on every momentum scale

Orthogonality to all nonzero translates gives a uniform bound on the
spectral density of each innovation, including a difference of two
innovations. The real multipliers then give a bound for the spectral
density of the original cut difference.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


namespace ChargeSpectrum

variable {D : ChargeSpectrum q κ} {a b : Hs d} {W V K : ℝ}


lemma coefficient_change (ha : a ∈ D.space) (hb : b ∈ D.space)
    (hW : 1 ≤ W) (hV : 1 ≤ V) :
    ∀ᵐ p ∂brillouin ⊗ₘ κ, ‖D.coefficient (a-b) p‖^2 ≤
      2 * ‖D.coefficient (innovation W a - innovation V b) p‖^2 +
      (8*(W-V)^2/V^2)*‖D.coefficient (innovation V b) p‖^2 := by
  rw [map_sub,map_sub]
  filter_upwards [innovation_value W ha,innovation_value V hb,
    Lp.coeFn_sub (D.coefficient a) (D.coefficient b),
    Lp.coeFn_sub (D.coefficient (innovation W a)) (D.coefficient (innovation V b))]
    with p h₀ h₁ h₂ h₃
  rw [h₂,h₃,Pi.sub_apply,Pi.sub_apply,h₀,h₁]
  exact real_factor_difference hW hV (Abel.phase_norm p.1) _ _

variable [IsMarkovKernel κ]

lemma coefficient_integrable (D : ChargeSpectrum q κ) (x : Hs d) :
    ∀ᵐ k ∂brillouin, Integrable (fun z => ‖D.coefficient x (k,z)‖^2) (κ k) := by
  have hi : Integrable (fun p => ‖D.coefficient x p‖^2) (brillouin ⊗ₘ κ) :=
    MemLp.integrable_norm_pow (p := 2) (by norm_num; exact Lp.memLp _) two_ne_zero
  exact ((Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi).1

lemma density_change (ha : a ∈ D.space) (hb : b ∈ D.space)
    (hW : 1 ≤ W) (hV : 1 ≤ V) :
    ∀ᵐ k ∂brillouin, D.density (a-b) k ≤
      2 * D.density (innovation W a - innovation V b) k +
        (8*(W-V)^2/V^2)*D.density (innovation V b) k := by
  filter_upwards [Measure.ae_ae_of_ae_compProd (coefficient_change ha hb hW hV),
    D.coefficient_integrable (a-b),D.coefficient_integrable (innovation W a - innovation V b),
    D.coefficient_integrable (innovation V b)] with k he hx hy hz
  unfold density
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hy.const_mul _) (hz.const_mul _)]
  exact integral_mono_ae hx ((hy.const_mul _).add (hz.const_mul _)) he

lemma flat_variance (ha : a ∈ D.space) (h : ∀ m : ℕ, 0 < m → ⟪a,Sh (-(m:ℤ)) a⟫_ℂ = 0) :
    ∀ᵐ k ∂brillouin, D.density a k ≤ 4 * π * ‖a‖^2 := by
  have h' := flat_density ha h
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg a)] at h'
  exact h'

omit [IsMarkovKernel κ] in
private lemma density_arithmetic {x y z : ℝ} (hV : 0 < V)
    (h : x ≤ 2*y + (8*(W-V)^2/V^2)*z)
    (hy : y ≤ 4*π*(3*(W+V)*‖a-b‖^2+K*(W-V)^2))
    (hz : z ≤ 4*π*(2*K*V^2)) :
    x ≤ 24*π*(W+V)*‖a-b‖^2 + 72*π*K*(W-V)^2 := by
  have hz' := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 8*(W-V)^2/V^2)
  rw [show 8*(W-V)^2/V^2*(4*π*(2*K*V^2)) = 64*π*K*(W-V)^2 by field_simp; ring] at hz'
  linarith

theorem predicted_density (ha : a ∈ D.space) (hb : b ∈ D.space)
    (hW : Predicted W a) (hV : Predicted V b) (hv : ‖b‖^2 ≤ K*V) :
    ∀ᵐ k ∂brillouin, D.density (a-b) k ≤
      24*π*(W+V)*‖a-b‖^2 + 72*π*K*(W-V)^2 := by
  have hV' : 0 < V := zero_lt_one.trans_le hV.width
  have h₀ := flat_variance (innovation_mem V hb) (hV.orthogonal hV)
  have h₁ := flat_variance (D.space.sub_mem (innovation_mem W ha) (innovation_mem V hb))
    (hW.orthogonal_sub hV)
  filter_upwards [density_change ha hb hW.width hV.width,h₀,h₁] with k h h₀' h₁'
  refine density_arithmetic hV' h
    (h₁'.trans (mul_le_mul_of_nonneg_left (hW.variance_sub_le hV hv) (by positivity))) ?_
  refine h₀'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [hV.variance]
  linarith [mul_le_mul_of_nonneg_left hv hV'.le,sq_nonneg ‖b‖]

end ChargeSpectrum
end Kpz.Profile.Cut
