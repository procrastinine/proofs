module

public import Quench.Three.Line.Normalize

/-!
# The measured spin harmonics in both orders of limits
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic

open Modular
open scoped Real

variable {w : ℕ → Weights} {u C a r θ t : ℝ} {j : ℕ} {z : ℂ}

open SpinTorus RowSpectrum Real Spectral
open scoped Classical

variable {M m l : ℕ} {f : Colour → ℝ}
local notation "Ω₀" => (ringVacuum Colour M)
local notation "X" => (Fin M → Colour)

open Window
local notation "x₀" => (2/15:ℝ)

variable {ι : Type*} {b : Filter ι} {N L : ι → ℕ} [∀ i, NeZero (N i)]
  {S : ∀ i, RowSpectrum Colour (N i)} {β p : ι → ℝ} {κ : ℝ}

/-- Here L is the length of the actual spatial ring. We only require that
it tend to infinity in thermal units. No bound on its growth is imposed. -/
theorem cut_harmonic (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (hn : Tendsto N b atTop) (ho : ∀ i, (S i).Orthonormal)
    (ht : ∀ᶠ i in b, |velocity ell*β i-N i| ≤ 1)
    (hl : Tendsto (fun i => (L i:ℝ)/N i) b atTop)
    (hp : Tendsto (fun i => p i * N i) b (𝓝 (2*π*κ))) (e : ℝ) (k : ℤ) :
    Tendsto (fun i => cutSample e (β i) f k (p i) (L i) (N i) / magneticMass (S i) f) b
      (𝓝 (calibration * Thermal.sample (Thermal.normalized x₀) κ k.natAbs)) := by
  let J i := min (L i) (circumference (N i))
  let A i := cutSample e (β i) f k (p i) (J i) (N i)
  let Q i := cutSample e (β i) f k (p i) (L i) (N i)
  let V i := vacuumSample (S i) f k (p i)
  have hj : Tendsto (fun i => (J i:ℝ)/N i) b atTop := narrower hn hl
  obtain ⟨B,hB,h⟩ := inside_aspect hf hv k
  obtain ⟨D,hD,h'⟩ := outside_aspect hf hv
  have h₁ : Tendsto (fun i => (Q i-A i) / magneticMass (S i) f) b (𝓝 0) := by
    refine negligible_power hf hv hn ho hD.le ?_
    filter_upwards [hn.eventually h',ht] with i hi ht'
    exact hi _ ht' (L i) e k (p i)
  have hu := (aspect_vanish hj).const_mul B
  rw [mul_zero] at hu
  have h₂ : Tendsto (fun i => (A i-V i) / magneticMass (S i) f) b (𝓝 0) := by
    refine negligible hf hv hn ho (by norm_num : (0:ℝ) ≤ 16386) hu ?_
    filter_upwards [hn.eventually h,ht,(thermal_size hn ht).eventually (eventually_ge_atTop 0),
      hj.eventually (eventually_ge_atTop 2)] with i hi ht' hβ hr
    rw [le_div_iff₀ (by exact_mod_cast NeZero.pos (N i))] at hr
    exact hi (S i) (ho i) _ hβ ht' _ (by exact_mod_cast hr) (min_le_right _ _) e (p i)
  have h₃ := sample_primary hf hv hn ho hp k
  have hz := (h₁.add h₂).add h₃
  rw [zero_add,zero_add] at hz
  refine hz.congr fun i => ?_
  change (Q i - A i) / _ + (A i - V i) / _ + V i / _ = Q i / _
  ring

theorem line_harmonic (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (hn : Tendsto N b atTop) (ho : ∀ i, (S i).Orthonormal)
    (ht : ∀ᶠ i in b, |velocity ell*β i-N i| ≤ 1)
    (hp : Tendsto (fun i => p i * N i) b (𝓝 (2*π*κ))) (e : ℝ) (k : ℤ) :
    Tendsto (fun i => Spatial.coefficient e (β i) f (p i) k / N i / magneticMass (S i) f) b
      (𝓝 (calibration * Thermal.sample (Thermal.normalized x₀) κ k.natAbs)) := by
  obtain ⟨B,hB,h⟩ := cut_bound hf hv
  let A i := cutSample e (β i) f k (p i) (circumference (N i)) (N i)
  let V i := Spatial.coefficient e (β i) f (p i) k / N i
  have h₁ : Tendsto (fun i => (A i-V i) / magneticMass (S i) f) b (𝓝 0) := by
    refine negligible_power hf hv hn ho hB.le ?_
    filter_upwards [hn.eventually h,ht] with i hi ht'
    exact hi _ ht' _ le_rfl e k (p i)
  have h₂ := cut_harmonic hf hv hn ho ht (wide hn) hp e k
  have hz := h₂.sub h₁
  rw [sub_zero] at hz
  exact hz.congr fun i => by
    change A i / _ - (A i - V i) / _ = V i / _
    ring

end Quench.Potts.Three.Magnetic
end
