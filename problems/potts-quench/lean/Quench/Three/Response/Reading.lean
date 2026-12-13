module

public import Quench.Three.Line.Spectrum

/-!
# Three-state spin release with an independent absolute calibration
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic

open Modular
open scoped Real

variable {w : ℕ → Weights} {u C a r θ t : ℝ} {j : ℕ} {z : ℂ}

open Real Spectral
open scoped Classical
local notation "x₀" => (2/15:ℝ)

variable {f : Colour → ℝ} {κ T : ℝ} {L : ℕ → ℕ} {β p U : ℕ → ℝ}

variable {N : ℕ → ℕ} [∀ i, NeZero (N i)] {S : ∀ i, RowSpectrum Colour (N i)}

/-- At simultaneous low temperature and large volume one may measure the
derivative directly on the finite ring. The normalization is determined
by a shorter ring whose length agrees with vβ up to rounding. -/
theorem joint_absolute (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (hn : Tendsto N atTop atTop) (ho : ∀ i, (S i).Orthonormal)
    (ht : ∀ᶠ i in atTop, |velocity ell*β i-N i| ≤ 1)
    (hl : Tendsto (fun i => (L i:ℝ)/N i) atTop atTop)
    (hp : Tendsto (fun i => p i * N i) atTop (𝓝 (2*π*κ)))
    (hP : ∀ᶠ i in atTop, ∃ j : ℤ, p i*L i = 2*π*j) (hU : Tendsto U atTop (𝓝 T)) :
    Tendsto (fun i => deriv (Kubo.release (β i) (p i) (β i*U i/(2*π)) f (L i)) 0 /
      (β i * units (S i) f)) atTop (𝓝 (Thermal.profile x₀ (κ,T))) := by
  have h := Thermal.scaled_moving (units_pos hf hv hn ho)
    (Thermal.profile_trace (by norm_num : 0 < x₀) (by norm_num) κ)
    (finite_reading hf hv hn ho ht hl hp hP) hU
  refine h.congr' ?_
  filter_upwards [hP,(thermal_size hn ht).eventually (eventually_gt_atTop 0),
    hl.eventually (eventually_gt_atTop 0)] with i hi hβ hl'
  have hl₀ : 0 < (L i:ℝ) :=
    (div_pos_iff_of_pos_right (by exact_mod_cast NeZero.pos (N i))).mp hl'
  let : NeZero (L i) := ⟨(Nat.cast_pos.mp hl₀).ne'⟩
  rw [(Kubo.derivative (β i) hf hi (U i)).deriv,mul_div_mul_left _ _ hβ.ne']

/-- Taking the thermodynamic limit first gives exactly the same
normalization and exactly the same relaxation curve. -/
theorem line_absolute (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (hn : Tendsto N atTop atTop) (ho : ∀ i, (S i).Orthonormal)
    (ht : ∀ᶠ i in atTop, |velocity ell*β i-N i| ≤ 1)
    (hp : Tendsto (fun i => p i * N i) atTop (𝓝 (2*π*κ))) (hU : Tendsto U atTop (𝓝 T)) :
    Tendsto (fun i => Kubo.lineResponse (β i) (p i) (U i) f /
      (β i * units (S i) f)) atTop (𝓝 (Thermal.profile x₀ (κ,T))) := by
  have h := Thermal.scaled_moving (units_pos hf hv hn ho)
    (Thermal.profile_trace (by norm_num : 0 < x₀) (by norm_num) κ)
    (infinite_reading hf hv hn ho ht hp) hU
  refine h.congr' ?_
  filter_upwards [(thermal_size hn ht).eventually (eventually_gt_atTop 0)] with i hβ
  rw [Kubo.lineResponse,mul_div_mul_left _ _ hβ.ne']

end Quench.Potts.Three.Magnetic
end
