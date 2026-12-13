module

public import Quench.Three.Dilation.Contact

/-!
# Dyadic comparison at fixed exterior separation

Choose the block side to be a fixed fraction of the smaller
separation. All rounding takes place before the passage to the
limiting trace.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic.Dilation

open Filter Topology Real SpinTorus FK Spectral RowSpectrum
open Quench.Potts.Three.Modular
open Contact (Ratio)

local notation "γ₀" => (26/25:ℝ)
local notation "ζ₀" => (9/10:ℝ)
local notation "η₀" => (4/15:ℝ)
local notation "x₀" => (2/15:ℝ)

variable {f : Colour → ℝ} {d x y z b c r B K : ℝ}
  {ι : Type} {l : Filter ι} {v : Ultrafilter ι} {N J M T U : ι → ℕ}

def contactScale := 4*(1+phaseScale)

theorem contactScale_pos : 0 < contactScale := by
  unfold contactScale
  have := phaseScale_pos
  positivity

theorem step_size (hy : 0 < y) :
    y/contactScale < y/2 ∧ phaseScale * (y/contactScale) < y/2 := by
  have hc := contactScale_pos
  have hp := phaseScale_pos
  rw [← mul_div_assoc,div_lt_div_iff₀ hc zero_lt_two,div_lt_div_iff₀ hc zero_lt_two]
  unfold contactScale
  constructor <;> nlinarith [mul_pos hp hy]

theorem step (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) (hd : d ∈ Set.Ioc (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} {v : Ultrafilter ι} {N : ι → ℕ} [∀ i, NeZero (N i)]
      {S : ∀ i, RowSpectrum Colour (N i)} {w y}, Realization v S f w → y ∈ Set.Ioc (0:ℝ) d →
      heat w (d+y) y ≤ C*y^(-η₀) + 1/8 * heat w (d+y/2) (y/2) := by
  obtain ⟨A,hA,h⟩ := rectangle_upper hf hv hd
  have hc := contactScale_pos
  refine ⟨A*contactScale^η₀,by positivity,?_⟩
  intro ι v N hn S w y hw hy
  have hy₀ := hy.1
  have hd₀ := hd.1
  let T (i : ι) := Contact.width (y/2) (N i)
  let U (i : ι) := Contact.width (d+y/2) (N i)
  let J (i : ι) := Contact.width (y/contactScale) (N i)
  have ht : Ratio v T N (y/2) := Contact.width_ratio hw.large (by positivity)
  have hu : Ratio v U N (d+y/2) := Contact.width_ratio hw.large (by positivity)
  have hj : Ratio v J N (y/contactScale) := Contact.width_ratio hw.large (by positivity)
  have ht' : Ratio v (fun i => T i + T i) N y := by
    simpa only [add_halves] using sum_ratio ht ht
  have hu' : Ratio v (fun i => U i + T i) N (d+y) := by
    simpa only [add_assoc,add_halves] using sum_ratio hu ht
  have hy' : y+(d+y) ∈ Set.Icc d 3 := ⟨by linarith,by linarith [hd.2,hy.2]⟩
  obtain ⟨h₁,h₂⟩ := step_size hy₀
  have hh := h hw.large (sum_ratio ht' hu') hy' hj ⟨by positivity,by linarith [hy.2]⟩
  have hu₁ := hw.heat_limit hu' (by positivity) ht' hy₀
  have hu₂ := hw.heat_limit hu (by positivity) ht (by positivity)
  have h₃ : A*contactScale^η₀*y^(-η₀) = A*(y/contactScale)^(-η₀) := by
    rw [div_rpow hy₀.le hc.le,rpow_neg hc.le,div_inv_eq_mul]
    ring
  rw [h₃]
  refine le_of_tendsto_of_tendsto hu₁ ((hu₂.const_mul (1/8)).const_add _) ?_
  have hx := (Tendsto.const_mul phaseScale hj).eventually_lt (show
    Tendsto (fun i => (T i:ℝ)/N i) v (𝓝 (y/2)) from ht) h₂
  filter_upwards [hh,hx,hj.compare ht h₁,ht.compare hu (by linarith),
    ht.compare (ratio_self hw.large) (by linarith [hy.2,hd.2]),
    (ratio_large hw.large hj (by positivity)).eventually (eventually_gt_atTop 0)]
    with i hi hh h₄ h₅ h₆ h₇
  have hp : (0:ℝ) < N i := by exact_mod_cast NeZero.pos _
  rw [← mul_div_assoc,div_lt_div_iff_of_pos_right hp] at hh
  have he := axis_step calibrated f (by omega : 0 < T i) h₆.le h₇ hh.le
    (by omega : J i ≤ T i+T i+1) h₅.le
  rw [div_le_iff₀ (hw.positive i),add_mul,mul_assoc (1/8:ℝ),div_mul_cancel₀ _
    (hw.positive i).ne']
  exact he.trans (add_le_add hi le_rfl)

theorem rough (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) (hd : d ∈ Set.Ioc (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} {v : Ultrafilter ι} {N : ι → ℕ} [∀ i, NeZero (N i)]
      {S : ∀ i, RowSpectrum Colour (N i)} {w y}, Realization v S f w → y ∈ Set.Ioc (0:ℝ) d →
      heat w (d+y) y ≤ C/y^2 := by
  obtain ⟨A,hA,h⟩ := rough_axis hf hv hd
  refine ⟨A,hA,?_⟩
  intro ι v N hn S w y hw hy
  have ht := Contact.width_ratio hw.large hy.1
  have hu := Contact.width_ratio hw.large (add_pos hd.1 hy.1)
  refine le_of_tendsto (hw.heat_limit hu (add_pos hd.1 hy.1) ht hy.1) ?_
  exact (h hw.large hu ht hy).mono fun i hi => (div_le_iff₀ (hw.positive i)).mpr hi

end Quench.Potts.Three.Magnetic.Dilation
