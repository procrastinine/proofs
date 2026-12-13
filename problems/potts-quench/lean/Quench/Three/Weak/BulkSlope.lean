module

public import Quench.Three.Weak.BulkCalibration
public import Quench.Kubo.SpinSymmetry

/-!
# Finite-volume linearization with an explicit dependence on the field mass
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open Kubo Matrix Spectral SpinTorus Real
open scoped Classical Matrix.Norms.Operator

variable {N n : ℕ} {β R M b K s : ℝ} {f : Colour → ℝ} {g : Fin n → Colour → ℝ}

local notation "X" => (Fin n → Colour)

open Spatial
variable {B U Z : ℕ → ℝ} {k W L : ℕ → ℕ} {T z : ℝ} {a : Colour → ℝ}

theorem spinField_scale (g : Fin n → Colour → ℝ) (v : ℝ) :
    spinField (v • g) = v • spinField g := by
  rw [spinField,spinField,Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  ext x y
  by_cases h : x = y <;> simp [Twist.site,h]

theorem fieldSize_scale (g : Fin n → Colour → ℝ) (v : ℝ) :
    fieldSize (v • g) = |v| * fieldSize g := by
  simp only [fieldSize,Pi.smul_apply,smul_eq_mul,abs_mul,mul_sum]

theorem weak_scale (g : Fin n → Colour → ℝ) {v : ℝ} (hv : 0 < v) :
    weakReading β T f n (v⁻¹ • g) (v*z) = weakReading β T f n g z := by
  rw [weakReading,weakReading,spatial,spatial,spinField_scale,smul_smul,
    show fieldCoupling β * (v*z) * v⁻¹ = fieldCoupling β * z by field_simp]

theorem scaled_control (hβ : Tendsto B atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * B i)) atTop atTop) (hk : 0 ≤ K) :
    ∃ r J : ℝ, 0 < r ∧ 0 < J ∧ ∀ᶠ i in atTop,
      ∀ f : Colour → ℝ, ∑ a, f a = 0 → FK.spinVariance f = 1 →
      ∀ g : Fin (L i) → Colour → ℝ, (∀ j, ∑ a, g j a = 0) →
      ∀ v : ℝ, 0 < v → fieldSize g ≤ v * (K * fieldLength (B i)) →
      ∀ T z : ℝ, v * |z| < r → z ≠ 0 →
      |weakReading (B i) T f (L i) g z / z -
        deriv (spatial (B i) (B i*T/(2*π)) f (L i) g) 0 / susceptibility (B i) standard| ≤
        J * (v^2 * |z|) := by
  obtain ⟨r,J,hr,hJ,h⟩ := weak_control hβ hl hk
  refine ⟨r,J,hr,hJ,?_⟩
  filter_upwards [h] with i hi
  intro f hf hv g hg v hp hsize t z hz hne
  have h₁ (j) : ∑ a, (v⁻¹ • g) j a = 0 := by
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,hg,mul_zero]
  have h₂ : fieldSize (v⁻¹ • g) ≤ K * fieldLength (B i) := by
    rw [fieldSize_scale,abs_of_pos (by positivity),inv_mul_le_iff₀ hp]
    exact hsize
  have hh := hi f hf hv _ h₁ h₂ t (v*z) (by rwa [abs_mul,abs_of_pos hp]) (mul_ne_zero hp.ne' hne)
  rw [weak_scale _ hp,(spatial_deriv _ _ _ _).deriv,spinField_scale,map_smul,smul_eq_mul,
    abs_mul,abs_of_pos hp] at hh
  rw [(spatial_deriv _ _ _ _).deriv]
  have h₃ (x y a : ℝ) : x/(v*z) - v⁻¹*y/a = v⁻¹*(x/z - y/a) := by
    rw [div_eq_mul_inv _ (_*_)]
    simp only [_root_.mul_inv_rev, div_eq_mul_inv]
    ring
  rw [h₃,abs_mul,abs_of_pos (by positivity),inv_mul_le_iff₀ hp] at hh
  exact hh.trans_eq (by ring)

theorem uniform_derivative [NeZero n] (β t : ℝ) (hf : ∑ i, f i = 0)
    (hv : FK.spinVariance f = 1) (a : Colour → ℝ) :
    deriv (spatial β t f n (fun _ => a)) 0 =
      spinDot f a * deriv (release β 0 t standard n) 0 := by
  rw [spatial_sum hf hv,← unit_mode hf hv standard_centred standard_unit,response_sum]
  simp only [zero_mul,Real.cos_zero,one_mul,mul_sum]

theorem bulk_slope (hβ : Tendsto B atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * B i)) atTop atTop)
    (hu : Tendsto U atTop (𝓝 T)) :
    Tendsto (fun i => deriv (release (B i) 0 (B i*U i/(2*π)) standard (L i)) 0 /
      susceptibility (B i) standard) atTop (𝓝 (Thermal.profile (2/15) (0,T))) :=
  normalized_limit (scale_pos standard_centred standard_unit hβ)
    (joint_scale standard_centred standard_unit hβ hl (p := fun _ => 0) (κ := 0)
      (by simp) (.of_forall fun _ => ⟨0,by simp⟩) hu)
    (susceptibility_limit standard_centred standard_unit hβ)

end Quench.Potts.Three.Magnetic
end
