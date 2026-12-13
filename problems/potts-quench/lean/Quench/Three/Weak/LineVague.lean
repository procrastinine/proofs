module

public import Quench.Three.Weak.Line

/-!
# Scaling of an infinite-chain quench from vague convergence of the applied field
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open Kubo Matrix Spectral SpinTorus Real
open scoped Classical Matrix.Norms.Operator

variable {N n : ℕ} {β R M b K s : ℝ} {f : Colour → ℝ} {g : Fin n → Colour → ℝ}

local notation "X" => (Fin n → Colour)

open Thermal
local notation "x₀" => (2/15:ℝ)
variable {B U Z : ℕ → ℝ} {L : ℕ → ℕ} {T z ε : ℝ}

open Spatial.Arcs MeasureTheory
variable {G : ℕ → ℤ → Colour → ℝ} {F : ℕ → Colour → ℝ}

variable {μ ν : Measure ℝ}

def lineSample (β : ℝ) (f : Colour → ℝ) (g : ℤ → Colour → ℝ) (φ : ℝ → ℝ) :=
  (fieldLength β)⁻¹ * ∑' j, spinDot f (g j) * φ (j/fieldLength β)

/-- Vague convergence of the signed, projected field on the line. -/
def LineProjectedLimit (B : ℕ → ℝ) (F : ℕ → Colour → ℝ) (G : ℕ → ℤ → Colour → ℝ)
    (μ ν : Measure ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun i => lineSample (B i) (F i) (G i) φ) atTop
      (𝓝 ((∫ x, φ x ∂μ) - ∫ x, φ x ∂ν))

theorem sample_truncation (hβ : Tendsto B atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * B i)) atTop atTop)
    {φ : ℝ → ℝ} (hk : HasCompactSupport φ) :
    ∀ᶠ i in atTop, ∀ f g,
      lineSample (B i) f g φ = sampleField (B i) f (cutField g (L i)) φ := by
  obtain ⟨R,hR⟩ := hk.isCompact.isBounded.subset_ball (0 : ℝ)
  have h₀ : Tendsto (fun i => (L i:ℝ)/fieldLength (B i)) atTop atTop := by
    refine (hl.atTop_mul_const (show 0 < 2*π by positivity)).congr fun i => ?_
    simp only [fieldLength,div_div_eq_mul_div,div_mul_eq_mul_div]
  filter_upwards [hβ.eventually (eventually_gt_atTop 0),
    h₀.eventually (eventually_gt_atTop (2*R))] with i hi he
  intro f g
  rw [lineSample,sampleField]
  refine congrArg _ (sum_signedIndex (n := L i)
    (F := fun j => spinDot f (g j) * φ (j/fieldLength (B i))) ?_)
  intro j hj
  by_cases h : φ ((j:ℝ)/fieldLength (B i)) = 0
  · rw [h,mul_zero]
  have hh := Metric.mem_ball.mp (hR (subset_tsupport φ h))
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (fieldLength_pos hi)] at hh
  have ht : 2 * (|(j:ℝ)| / fieldLength (B i)) < L i / fieldLength (B i) := by linarith
  rw [← mul_div_assoc,div_lt_div_iff_of_pos_right (fieldLength_pos hi),
    ← Int.cast_abs,← Int.natCast_natAbs] at ht
  exact (hj (Spatial.included_of_abs (by exact_mod_cast ht))).elim

theorem LineProjectedLimit.truncate (h : LineProjectedLimit B F G μ ν)
    (hβ : Tendsto B atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * B i)) atTop atTop) :
    ProjectedLimit B F (fun i => cutField (G i) (L i)) μ ν := by
  intro φ hc hk
  exact (h φ hc hk).congr' ((sample_truncation hβ hl hk).mono fun i he => he _ _)

/-- The measured signal on the line for arbitrary mixtures of moving point
sources and extended fields of bounded total variation. -/
theorem line_weak_vague [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hβ : Tendsto B atTop atTop)
    (hu : Tendsto U atTop (𝓝 T)) (hz : Tendsto Z atTop (𝓝 0))
    (hne : ∀ᶠ i in atTop, Z i ≠ 0)
    (hf : ∀ i, ∑ a, F i a = 0) (hv : ∀ i, FK.spinVariance (F i) = 1)
    (hg : ∀ i j, ∑ a, G i j a = 0) (hk : 0 ≤ K)
    (hs : ∀ᶠ i in atTop, Summable (siteSize (G i)))
    (hk' : ∀ᶠ i in atTop, (∑' j, siteSize (G i) j) ≤ K * fieldLength (B i))
    (h : LineProjectedLimit B F G μ ν) :
    Tendsto (fun i => lineWeak (B i) (U i) (F i) (G i) (Z i) / Z i)
      atTop (𝓝 ((∫ r, pointProfile x₀ (r,T) ∂μ) - ∫ r, pointProfile x₀ (r,T) ∂ν)) := by
  refine infinite_from_rings hβ hs fun L hl => ?_
  refine weak_vague_quench hβ hl hu hz hne hf hv (fun i _ => hg i _) hk ?_
    (h.truncate hβ hl)
  filter_upwards [hs,hk'] with i hi he
  exact (fieldSize_le hi _).trans he

end Quench.Potts.Three.Magnetic
end
