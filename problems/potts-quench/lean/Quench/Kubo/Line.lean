module

public import Quench.Kubo.Ring
public import Quench.Potts.Columns.Infinite
public import Quench.Potts.Columns.High
public import Quench.Thermal.Compact

/-!
# An infinite-volume response spectrum for the critical Potts chain at fixed temperature
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Kubo

open MeasureTheory Real
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {β p t T : ℝ} {f : C → ℝ} {n : ℕ}

/-- Approximate any real momentum by a momentum of each ring. -/
theorem compatible_momenta (p : ℝ) :
    ∃ P : ℕ → ℝ, Tendsto P atTop (𝓝 p) ∧
      ∀ᶠ n in atTop, ∃ l : ℤ, P n*n = 2*π*l := by
  let k (n : ℕ) := ⌊(p/(2*π))*n⌋
  let P (n : ℕ) := (2*π*k n)/n
  have hh (n : ℕ) (hn : 0 < n) : P n*n = 2*π*k n :=
    div_mul_cancel₀ _ (by positivity)
  refine ⟨P,?_,(eventually_gt_atTop 0).mono fun n hn => ⟨_,hh n hn⟩⟩
  have hz : Tendsto (fun n : ℕ => 2*π/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hz
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hu : (2*π)*(k n:ℝ) ≤ p*n := by
    have h := mul_le_mul_of_nonneg_left (Int.floor_le (p/(2*π)*n))
      (show (0:ℝ) ≤ 2*π by positivity)
    rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)] at h
    exact h
  have hl : p*n < (2*π)*((k n:ℝ)+1) := by
    have h := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (p/(2*π)*n))
      (show (0:ℝ) < 2*π by positivity)
    rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)] at h
    exact h
  rw [Real.dist_eq,le_div_iff₀ (by positivity),← abs_of_pos (show (0:ℝ) < n by positivity),
    ← abs_mul,sub_mul,hh n hn,abs_le]
  constructor <;> linarith [pi_pos]

theorem reading_limit (hβ : 0 ≤ β) (hc : ∑ c, f c = 0)
    {N : ℕ → ℕ} {P : ℕ → ℝ} (hn : Tendsto N atTop atTop)
    (hp : Tendsto P atTop (𝓝 p)) (hP : ∀ᶠ i in atTop, ∃ l : ℤ, P i*N i = 2*π*l) (m : ℕ) :
    Tendsto (fun i => Thermal.reading (spectrum β (P i) f (N i)) m) atTop
      (𝓝 (Spatial.coefficient (bulkEnergy C) β f p m)) := by
  refine (Spatial.coefficient_limit hβ (bulkEnergy C) hc hn hp hP m).congr' ?_
  filter_upwards [hP,hn.eventually (eventually_gt_atTop 0)] with i hi hni
  let : NeZero (N i) := ⟨hni.ne'⟩
  exact (reading β f hi m).symm

def Represents (β p : ℝ) (f : C → ℝ) (σ : FiniteMeasure ℝ) : Prop :=
  ∀ m : ℕ, Thermal.reading σ m = Spatial.coefficient (bulkEnergy C) β f p m

theorem spectral_limit (hβ : 0 ≤ β) (hc : ∑ c, f c = 0) (p : ℝ) :
    ∃ σ : FiniteMeasure ℝ, Represents β p f σ := by
  obtain ⟨P,hp,hP⟩ := compatible_momenta p
  exact Thermal.exists_spectrum_of_readings (reading_limit hβ hc tendsto_id hp hP)
    (Spatial.coefficient_tail hβ (bulkEnergy C) hc p)

/-- The cosine transform is independent of the choice of representing measure. -/
def lineSpectrum (β p : ℝ) (f : C → ℝ) : FiniteMeasure ℝ :=
  if h : ∃ σ, Represents β p f σ then h.choose else 0

theorem line_reading (hβ : 0 ≤ β) (hc : ∑ c, f c = 0) (p : ℝ) :
    Represents β p f (lineSpectrum β p f) := by
  have h := spectral_limit hβ hc p
  rw [lineSpectrum,dite_eq_left h]
  exact h.choose_spec

theorem Represents.unique {σ ρ : FiniteMeasure ℝ} (hσ : Represents β p f σ)
    (hρ : Represents β p f ρ) : Thermal.cosine σ = Thermal.cosine ρ := by
  refine (Thermal.cosine_trace σ).ext (Thermal.cosine_trace ρ) fun m => ?_
  rw [← Thermal.reading_eq,← Thermal.reading_eq,hσ m,hρ m]


/-- Infinite-volume linear response at the scaled age T. Physical time is βT/(2π). -/
def lineResponse (β p T : ℝ) (f : C → ℝ) :=
  β * Thermal.cosine (lineSpectrum β p f) T

theorem response_initial (hβ : 0 ≤ β) (hc : ∑ c, f c = 0) (p : ℝ) :
    lineResponse β p 0 f = β * Spatial.coefficient (bulkEnergy C) β f p 0 := by
  rw [lineResponse,Thermal.cosine_zero,← Thermal.reading_zero,line_reading hβ hc p 0]
  rfl

/-- The line response is the thermodynamic limit of the derivative of
the finite preparation with respect to the physical field. It is
independent of how the allowed momenta approach the chosen mode. -/
theorem thermodynamic (hβ : 0 ≤ β) (hc : ∑ c, f c = 0)
    {N : ℕ → ℕ} {P U : ℕ → ℝ} (hn : Tendsto N atTop atTop)
    (hp : Tendsto P atTop (𝓝 p)) (hP : ∀ᶠ i in atTop, ∃ l : ℤ, P i*N i = 2*π*l)
    (ht : Tendsto U atTop (𝓝 T)) :
    Tendsto (fun i => deriv (release β (P i) (β*U i/(2*π)) f (N i)) 0)
      atTop (𝓝 (lineResponse β p T f)) := by
  have h : Thermal.HarmonicLimit (fun i => spectrum β (P i) f (N i))
      (Thermal.cosine (lineSpectrum β p f)) := by
    intro m
    rw [← Thermal.reading_eq,line_reading hβ hc p m]
    exact reading_limit hβ hc hn hp hP m
  refine ((h.moving (Thermal.cosine_trace _) ht).const_mul β).congr' ?_
  filter_upwards [hP,hn.eventually (eventually_gt_atTop 0)] with i hi hni
  let : NeZero (N i) := ⟨hni.ne'⟩
  exact (derivative β hc hi (U i)).deriv.symm
end Quench.Potts.Kubo
end
