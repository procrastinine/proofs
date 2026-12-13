module

public import Quench.Three.Line.Spectrum
public import Quench.Three.Energy

/-!
# The auxiliary ring with one site per unit of thermal length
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

def thermalRing (β : ℝ) := max 1 ⌊velocity ell * β⌋₊

instance (β : ℝ) : NeZero (thermalRing β) := ⟨by unfold thermalRing;omega⟩

def reference (β : ℝ) : RowSpectrum Colour (thermalRing β) :=
  Kubo.basis Colour (thermalRing β)

theorem reference_orthonormal (β : ℝ) : (reference β).Orthonormal :=
  Kubo.basis_orthonormal _ _

theorem speed_pos : 0 < velocity ell := velocity_pos ell_pos.le ell_upper

theorem ring_floor (hβ : Tendsto β atTop atTop) :
    ∀ᶠ i in atTop, thermalRing (β i) = ⌊velocity ell * β i⌋₊ := by
  filter_upwards [(tendsto_nat_floor_atTop.comp
    (hβ.const_mul_atTop speed_pos)).eventually (eventually_ge_atTop 1)] with i hi
  exact max_eq_right hi

theorem ring_length (hβ : Tendsto β atTop atTop) :
    Tendsto (fun i => thermalRing (β i)) atTop atTop :=
  (tendsto_nat_floor_atTop.comp (hβ.const_mul_atTop speed_pos)).congr' ((ring_floor hβ).mono fun _ h => h.symm)

theorem ring_close (hβ : Tendsto β atTop atTop) :
    ∀ᶠ i in atTop, |velocity ell * β i - thermalRing (β i)| ≤ 1 := by
  filter_upwards [ring_floor hβ,hβ.eventually (eventually_gt_atTop 0)] with i he hi
  rw [he,abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (mul_pos speed_pos hi).le))]
  linarith [Nat.lt_floor_add_one (velocity ell * β i)]

theorem thermal_ratio (hβ : Tendsto β atTop atTop) :
    Tendsto (fun i => (thermalRing (β i):ℝ)/(velocity ell * β i)) atTop (𝓝 1) := by
  refine (tendsto_nat_floor_div_atTop.comp (hβ.const_mul_atTop speed_pos)).congr' ?_
  filter_upwards [ring_floor hβ] with i he
  simp only [Function.comp_apply,he]

theorem ring_momentum (hβ : Tendsto β atTop atTop)
    (hp : Tendsto (fun i => p i * (velocity ell * β i)) atTop (𝓝 (2*π*κ))) :
    Tendsto (fun i => p i * thermalRing (β i)) atTop (𝓝 (2*π*κ)) := by
  have h := hp.mul (thermal_ratio hβ)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [hβ.eventually (eventually_gt_atTop 0)] with i hi
  have := speed_pos
  field_simp

theorem ring_aspect (hβ : Tendsto β atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * β i)) atTop atTop) :
    Tendsto (fun i => (L i:ℝ)/thermalRing (β i)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ hl
  filter_upwards [ring_floor hβ] with i he
  have hn := NeZero.pos (thermalRing (β i))
  have hx : 0 < ⌊velocity ell * β i⌋₊ := he ▸ hn
  rw [he]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (Nat.floor_le (Nat.pos_of_floor_pos hx).le)

end Quench.Potts.Three.Magnetic
end
