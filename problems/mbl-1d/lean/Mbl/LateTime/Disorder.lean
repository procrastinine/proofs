module

public import Mbl.LateTime.Ising
public import Mbl.Probability.PowerLaw
public import Mbl.Probability.Concentration

/-!
# Disorder-averaged longitudinal response

Uniform one-coordinate concentration of the transverse coefficients
suffices for a volume-independent lower bound of order γ⁴. The other
coefficients may depend on the same disorder. The spectral condition
is needed almost surely, with no quantitative bound on a gap.
-/

@[expose] public section
noncomputable section

open Matrix Filter MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace Mbl.LateTime

open Memory Memory.Ising Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def commutatorLimit (H A B : Matrix ι ι ℂ) :=
  limUnder atTop (mean fun t => hsSq (orbit H A t * B - B * orbit H A t))

/-- A pointwise spectral assumption independent of the enumeration
of the energies. -/
def RigidSpectrum (H : Matrix ι ι ℂ) : Prop :=
  ∃ U ∈ unitary (Matrix ι ι ℂ), ∃ E, coords U H = realDiag E ∧ Nonresonant E

variable {I J : Type*} [DecidableEq I] [Fintype I] [DecidableEq J]
    {μ : Measure (J → ℝ)} [IsProbabilityMeasure μ] {Q : ℝ → ℝ≥0∞}
    {γ g L ρ : ℝ} {i j : I} {σ : I → J}
    {D : (J → ℝ) → Bits I → ℝ}

def randomIsing (D : (J → ℝ) → Bits I → ℝ) (σ : I → J) (γ : ℝ) (x : J → ℝ) :=
  hamiltonian (D x) (fun i => γ * x (σ i))

/-- The nonnegative integral also permits choices of diagonal
parameters for which only pointwise certificates are available. -/
theorem ising_average (hi : ConditionalBound μ (σ i) Q) (hj : ConditionalBound μ (σ j) Q)
    (hg : 0 < g) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (h : ∀ᵐ x ∂μ, RigidSpectrum (randomIsing D σ γ x) ∧
      FlipBound (D x) i L ∧ FlipBound (D x) j L) :
    ENNReal.ofReal (2 * γ^4 * spinVariance g L ^ 2) * (1 - (Q (2*g) + Q (2*g))) ≤
      ∫⁻ x, ENNReal.ofReal (commutatorLimit (randomIsing D σ γ x) (siteZ i) (siteZ j)) ∂μ := by
  let F (k : J) := {x : J → ℝ | |x k| ≤ g}
  have hf (k : J) : MeasurableSet (F k) :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply _)) measurable_const
  have hm (k : J) (hk : ConditionalBound μ k Q) : μ (F k) ≤ Q (2*g) := by
    simpa only [div_one] using hk.small_ball (F := fun x => x k)
      (by norm_num : (0:ℝ)<1) hg.le (measurable_pi_apply k) (by intros; simp)
  let G := (F (σ i) ∪ F (σ j))ᶜ
  have hG : MeasurableSet G := ((hf _).union (hf _)).compl
  have hp : 1 - (Q (2*g) + Q (2*g)) ≤ μ G := by
    rw [show G = _ from rfl, measure_compl ((hf _).union (hf _)) (measure_ne_top _ _), measure_univ]
    exact tsub_le_tsub_left ((measure_union_le _ _).trans (add_le_add (hm _ hi) (hm _ hj))) _
  refine (mul_le_mul_right hp _).trans ?_
  rw [← lintegral_indicator_const hG]
  refine lintegral_mono_ae ?_
  filter_upwards [h] with x hx
  by_cases hx' : x ∈ G
  · rw [Set.indicator_of_mem hx']
    have h₁ : g ≤ |x (σ i)| := le_of_not_ge (fun he => hx' (Or.inl he))
    have h₂ : g ≤ |x (σ j)| := le_of_not_ge (fun he => hx' (Or.inr he))
    obtain ⟨⟨U,hU,E,hE,he⟩,hD,hD'⟩ := hx
    unfold randomIsing at hE
    obtain ⟨R,hr,hl⟩ := ising_uniform_zz hU hE he hD hD' hg hγ hγ'
      (by rw [abs_mul, abs_of_nonneg hγ]; exact mul_le_mul_of_nonneg_left h₁ hγ)
      (by rw [abs_mul, abs_of_nonneg hγ]; exact mul_le_mul_of_nonneg_left h₂ hγ)
    exact ENNReal.ofReal_le_ofReal (hl.trans_eq hr.tendsto.limUnder_eq.symm)
  · rw [Set.indicator_of_notMem hx']
    exact bot_le

theorem ising_density_average (hi : ConditionalBound μ (σ i) (powerLaw ρ 1))
    (hj : ConditionalBound μ (σ j) (powerLaw ρ 1))
    (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (h : ∀ᵐ x ∂μ, RigidSpectrum (randomIsing D σ γ x) ∧
      FlipBound (D x) i L ∧ FlipBound (D x) j L) :
    ENNReal.ofReal (γ^4 * spinVariance (1/(8*ρ)) L ^ 2) ≤
      ∫⁻ x, ENNReal.ofReal (commutatorLimit (randomIsing D σ γ x) (siteZ i) (siteZ j)) ∂μ := by
  have hm := ising_average hi hj (by positivity : 0 < 1/(8*ρ)) hγ hγ' h
  have he : powerLaw ρ 1 (2 * (1/(8*ρ))) = ENNReal.ofReal (1/4) := by
    rw [powerLaw, Real.rpow_one]
    congr 1
    field_simp
    ring
  rw [he, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)] at hm
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hm
  exact le_of_eq (by ring)

end Mbl.LateTime
