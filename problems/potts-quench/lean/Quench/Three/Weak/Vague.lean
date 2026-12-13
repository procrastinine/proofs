module

public import Quench.Three.Weak.Uniform

/-!
# Vague convergence of projected preparations, including drifting point masses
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

open MeasureTheory

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {F : ℕ → Colour → ℝ} {G : ∀ i, Fin (L i) → Colour → ℝ} {φ ψ : ℝ → ℝ}

/-- Test the signed lattice preparation in scaled coordinates, projecting every
site on the detector direction. -/
def sampleField (β : ℝ) (f : Colour → ℝ) (g : Fin n → Colour → ℝ) (φ : ℝ → ℝ) :=
  (fieldLength β)⁻¹ * ∑ j, spinDot f (g j) * φ (siteCoord (velocity ell * β) j)

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
/-- Only continuous compactly supported tests are needed. The limit is
written as the difference of finite positive measures. -/
def ProjectedLimit (B : ℕ → ℝ) (F : ℕ → Colour → ℝ)
    (G : ∀ i, Fin (L i) → Colour → ℝ) (μ ν : Measure ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun i => sampleField (B i) (F i) (G i) φ) atTop
      (𝓝 ((∫ x, φ x ∂μ) - ∫ x, φ x ∂ν))

theorem sampleField_diff (hβ : 0 < β) (hv : FK.spinVariance f = 1)
    (hg : fieldSize g ≤ K * fieldLength β) (hε : 0 ≤ ε) (hd : ∀ r, |φ r - ψ r| ≤ ε) :
    |sampleField β f g φ - sampleField β f g ψ| ≤ ε*(2*K) := by
  have hs := fieldLength_pos hβ
  rw [sampleField,sampleField,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hs),inv_mul_le_iff₀ hs,
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ j, |spinDot f (g j)| * ε) ?_ ?_
  · refine sum_le_sum fun j _ => ?_
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (hd _) (abs_nonneg _)
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right ((field_projection hv _).trans
    (mul_le_mul_of_nonneg_left hg (by norm_num))) hε).trans_eq ?_
  ring

theorem point_compact_test (hε : 0 < ε) (T : ℝ) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ HasCompactSupport φ ∧
      ∀ r, |pointProfile x₀ (r,T) - φ r| ≤ ε := by
  let p (r : ℝ) := pointProfile x₀ (r,T)
  have hc : Continuous p :=
    (point_continuous (by norm_num : 0 < x₀) (by norm_num)).comp
      (continuous_id.prodMk continuous_const)
  refine ⟨fun r => max (p r - ε) 0,(hc.sub continuous_const).max continuous_const,?_,?_⟩
  · refine HasCompactSupport.intro (isCompact_Icc (a := -ε⁻¹) (b := ε⁻¹)) ?_
    intro r hr
    have h : ε⁻¹ < |r| := lt_of_not_ge fun hh => hr (abs_le.mp hh)
    have ha := (inv_lt_iff_one_lt_mul₀ hε).mp h
    have hh := point_distance (by norm_num : 0 < x₀) (by norm_num) r T
    have hp : p r < ε :=
      lt_of_mul_lt_mul_left (hh.trans_lt (by linarith : 1 < |r| * ε)) (abs_nonneg _)
    exact max_eq_right (sub_nonpos.mpr hp.le)
  intro r
  have hp : 0 < p r := point_pos (by norm_num) (by norm_num) _
  change |p r - max (p r - ε) 0| ≤ ε
  rw [abs_of_nonneg (sub_nonneg.mpr (max_le (by linarith) hp.le))]
  linarith [le_max_left (p r - ε) 0]

theorem point_integral_test (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hd : ∀ r, |pointProfile x₀ (r,T) - φ r| ≤ ε) :
    |(∫ r, pointProfile x₀ (r,T) ∂μ) - ∫ r, φ r ∂μ| ≤ ε * μ.real Set.univ := by
  have hp : Continuous (fun r => pointProfile x₀ (r,T)) :=
    (point_continuous (by norm_num : 0 < x₀) (by norm_num)).comp
      (continuous_id.prodMk continuous_const)
  have hi : Integrable (fun r => pointProfile x₀ (r,T)) μ :=
    (integrable_const _).mono' hp.aestronglyMeasurable
      (ae_of_all _ fun r => point_bound (by norm_num) (by norm_num) r T)
  rw [← integral_sub hi (hc.integrable_of_hasCompactSupport hk),← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ hd)

theorem ProjectedLimit.target (h : ProjectedLimit B F G μ ν)
    (hβ : Tendsto B atTop atTop) (hv : ∀ i, FK.spinVariance (F i) = 1)
    (hk : 0 ≤ K) (hg : ∀ᶠ i in atTop, fieldSize (G i) ≤ K * fieldLength (B i)) (T : ℝ) :
    Tendsto (fun i => weakTarget (B i) T (F i) (G i)) atTop
      (𝓝 ((∫ r, pointProfile x₀ (r,T) ∂μ) - ∫ r, pointProfile x₀ (r,T) ∂ν)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (1 + 2*K + μ.real Set.univ + ν.real Set.univ)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨φ,hc,hs,hp⟩ := point_compact_test hd T
  have h₁ := point_integral_test μ hc hs hp
  have h₂ := point_integral_test ν hc hs hp
  filter_upwards [hβ.eventually (eventually_gt_atTop 0),hg,
    Metric.tendsto_nhds.mp (h φ hc hs) δ hd] with i hi h₃ h₄
  have h₅ := sampleField_diff hi (hv i) h₃ hd.le (φ := fun r => pointProfile x₀ (r,T)) hp
  have he : δ*(1+2*K+μ.real Set.univ+ν.real Set.univ) = ε :=
    div_mul_cancel₀ _ (by positivity)
  rw [Real.dist_eq] at h₄ ⊢
  change |sampleField (B i) (F i) (G i) (fun r => pointProfile x₀ (r,T)) - _| < ε
  rw [abs_lt] at h₄ ⊢
  rw [abs_le] at h₁ h₂ h₅
  constructor <;> linarith

theorem weak_vague_quench (hβ : Tendsto B atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * B i)) atTop atTop)
    (hu : Tendsto U atTop (𝓝 T)) (hz : Tendsto Z atTop (𝓝 0))
    (hne : ∀ᶠ i in atTop, Z i ≠ 0)
    (hf : ∀ i, ∑ a, F i a = 0) (hv : ∀ i, FK.spinVariance (F i) = 1)
    (hg : ∀ i j, ∑ a, G i j a = 0) (hk : 0 ≤ K)
    (hk' : ∀ᶠ i in atTop, fieldSize (G i) ≤ K * fieldLength (B i))
    (h : ProjectedLimit B F G μ ν) :
    Tendsto (fun i => weakReading (B i) (U i) (F i) (L i) (G i) (Z i) / Z i)
      atTop (𝓝 ((∫ r, pointProfile x₀ (r,T) ∂μ) - ∫ r, pointProfile x₀ (r,T) ∂ν)) :=
  weak_limit hβ hl hu hz hne hf hv hg hk hk' (h.target hβ hv hk hk' T)

end Quench.Potts.Three.Magnetic
end
