module

public import Quench.Three.Spin.AllLengths
public import Quench.Three.Vacuum.Integral

/-!
# The normalized vacuum sample on all three-colour circumferences

The leading squared spin matrix element gives an absolute calibration
of every harmonic, independent of the basis and the choice of
subsequence. Dividing by the zero-momentum static sample cancels
this matrix element. Its positive lower bound also controls the
denominator on the scale of the mean square magnetization.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Real Filter Topology SpinTorus Spectral RowSpectrum Modular FK

local notation "γ₀" => (26/25:ℝ)
local notation "ζ₀" => (9/10:ℝ)
local notation "x₀" => (2/15:ℝ)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} [∀ i, NeZero (N i)]
  {S : ∀ i, RowSpectrum Colour (N i)} {f : Colour → ℝ} {p : ι → ℝ} {κ : ℝ}

def magneticMass {m : ℕ} [NeZero m] (T : RowSpectrum Colour m) (f : Colour → ℝ) :=
  ∑ i ∈ Modular.window T origin, ∑ b ∈ Modular.window T ⟨2,0,0⟩, ‖T.spin f i b‖^2

def calibration := Thermal.intensity x₀ / (2*π)^2

theorem calibration_pos : 0 < calibration :=
  div_pos (Thermal.intensity_pos (by norm_num) (by norm_num)) (by positivity)

theorem sample_primary (hf : ∑ i, f i = 0) (hv : spinVariance f = 1)
    (hn : Tendsto N l atTop) (ho : ∀ i, (S i).Orthonormal)
    (hp : Tendsto (fun i => p i * N i) l (𝓝 (2*π*κ))) (k : ℤ) :
    Tendsto (fun i => vacuumSample (S i) f k (p i) / magneticMass (S i) f) l
      (𝓝 (calibration * Thermal.sample (Thermal.normalized x₀) κ k.natAbs)) := by
  have h := spin_reference hf hv
  rw [tendsto_iff_ultrafilter]
  intro v hl
  have hn' := hn.mono_left hl
  have h₁ : ∀ᶠ i in v, (1:ℝ)*N i ≤ N i := .of_forall fun _ => by simp
  have h₂ : ∀ᶠ i in v, (N i:ℝ) ≤ 1*N i := .of_forall fun _ => by simp
  obtain ⟨w,hw⟩ := h.compact one_pos one_pos hn' h₁ h₂ ho
  obtain ⟨W,rfl,hW⟩ := h.control one_pos one_pos hn' hn' h₁ h₂ ho hw
  have hm := hw.magnetic hf hv hn' ho
  have hx := hw.sample_limit hW h (by norm_num) hn' ho (hp.mono_left hl) k
  have ht := hx.div (hw (origin,⟨2,0,0⟩)) hm.ne'
  have he : W 0 (origin,⟨2,0,0⟩) / (2*π)^2 *
      Thermal.sample (Thermal.cylinder x₀) κ k.natAbs / W 0 (origin,⟨2,0,0⟩) =
      calibration * Thermal.sample (Thermal.normalized x₀) κ k.natAbs := by
    rw [calibration,Thermal.cylinder_sample (by norm_num) (by norm_num),
      Thermal.normalized_sample (by norm_num) (by norm_num)]
    field_simp
  rw [he] at ht
  refine ht.congr fun i => ?_
  exact div_div_div_cancel_right₀ (ceiling_pos hf hv γ₀ (NeZero.pos (N i))).ne' _ _

theorem sample_static (hf : ∑ i, f i = 0) (hv : spinVariance f = 1)
    (hn : Tendsto N l atTop) (ho : ∀ i, (S i).Orthonormal) :
    Tendsto (fun i => vacuumSample (S i) f 0 0 / magneticMass (S i) f) l
      (𝓝 calibration) := by
  have ht := sample_primary hf hv hn ho (κ := 0) (p := fun _ => 0)
    (by simpa only [zero_mul,mul_zero] using
      (tendsto_const_nhds (x := (0:ℝ)) (f := l))) 0
  have h₀ : 0 < x₀ := by norm_num
  have h₁ : x₀ < 1 := by norm_num
  have he := (Thermal.profile_initial h₀ h₁ 0).symm.trans (Thermal.profile_origin h₀ h₁)
  simpa only [Int.natAbs_zero,Thermal.normalized_sample h₀ h₁,he,mul_one] using ht

theorem magnetic_lower (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ [NeZero m] (T : RowSpectrum Colour m),
      T.Orthonormal → c * meanSpin normalization f m ≤ magneticMass T f := by
  obtain ⟨c,hc,h⟩ := magnetic_weight hf hv
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with m hm
  intro _ T ho
  have hp := NeZero.pos m
  exact (mul_le_mul_of_nonneg_left (mean_le_ceiling f γ₀ hp) hc.le).trans
    ((le_div_iff₀ (ceiling_pos hf hv γ₀ hp)).mp (hm T ho))

theorem sample_ratio (hf : ∑ i, f i = 0) (hv : spinVariance f = 1)
    (hn : Tendsto N l atTop) (ho : ∀ i, (S i).Orthonormal)
    (hp : Tendsto (fun i => p i * N i) l (𝓝 (2*π*κ))) (k : ℤ) :
    Tendsto (fun i => vacuumSample (S i) f k (p i) / vacuumSample (S i) f 0 0) l
      (𝓝 (Thermal.sample (Thermal.normalized x₀) κ k.natAbs)) := by
  have ht := (sample_primary hf hv hn ho hp k).div (sample_static hf hv hn ho) calibration_pos.ne'
  rw [mul_div_cancel_left₀ _ calibration_pos.ne'] at ht
  obtain ⟨c,hc,h⟩ := magnetic_lower hf hv
  refine ht.congr' ?_
  filter_upwards [hn.eventually h] with i hi
  exact div_div_div_cancel_right₀
    ((mul_pos hc (mean_pos hf hv (NeZero.pos _))).trans_le (hi _ (ho i))).ne' _ _

theorem sample_lower (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ [NeZero m] (T : RowSpectrum Colour m),
      T.Orthonormal → c * meanSpin normalization f m ≤ vacuumSample T f 0 0 := by
  obtain ⟨c,hc,h⟩ := magnetic_lower hf hv
  let I := Σ m : ℕ, { T : RowSpectrum Colour m // 0 < m ∧ T.Orthonormal }
  let N : I → ℕ := fun i => i.1
  let S : ∀ i, RowSpectrum Colour (N i) := fun i => i.2.val
  let L := comap N atTop
  let : ∀ i, NeZero (N i) := fun i => ⟨i.2.property.1.ne'⟩
  have hn : Tendsto N L atTop := tendsto_comap
  have ht := sample_static hf hv hn (S := S) (fun i => i.2.property.2)
  have hu := ht.eventually (lt_mem_nhds (half_lt_self calibration_pos))
  have hU := eventually_comap.mp hu
  refine ⟨calibration/2*c,mul_pos (half_pos calibration_pos) hc,?_⟩
  filter_upwards [h,hU] with m hm h₀
  intro _ T ho
  let i : I := ⟨m,T,NeZero.pos m,ho⟩
  have hi : calibration/2 < vacuumSample T f 0 0 / magneticMass T f := h₀ i rfl
  have hx := (mul_pos hc (mean_pos hf hv (NeZero.pos m))).trans_le (hm T ho)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hm T ho) (half_pos calibration_pos).le).trans
    ((lt_div_iff₀ hx).mp hi).le

end Quench.Potts.Three.Magnetic
