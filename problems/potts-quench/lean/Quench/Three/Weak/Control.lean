module

public import Quench.Three.Spin.TiltField
public import Quench.Three.Moments.Exponential
public import Quench.Three.Response.Grid

/-!
# Uniform estimates on the released spin at nonzero field
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open Kubo Matrix Spectral SpinTorus Real
open scoped Classical Matrix.Norms.Operator

variable {N n : ℕ} {β R M b K s : ℝ} {f : Colour → ℝ} {g : Fin n → Colour → ℝ}

local notation "X" => (Fin n → Colour)

variable {B U : ℕ → ℝ} {L : ℕ → ℕ} {T z : ℝ}

/-- The physical release in units of the independently measured spin amplitude.
The Hamiltonian of preparation has a field of strength $(S_\beta t_\beta b_\beta)^{-1}z$. -/
def weakReading (β T : ℝ) (f : Colour → ℝ) (n : ℕ)
    (g : Fin n → Colour → ℝ) (z : ℝ) :=
  (fieldAmplitude β)⁻¹ * spatial β (β*T/(2*π)) f n g (fieldCoupling β * z)

theorem field_axes_all (hβ : Tendsto B atTop atTop) :
    ∃ R M : ℝ, 0 < R ∧ 0 < M ∧ ∀ᶠ i in atTop,
      0 < susceptibility (B i) standard ∧
      ∀ n : ℕ, thermalRing (B i) ≤ n → AxisBounded n (B i) (fieldAmplitude (B i)) M R := by
  obtain ⟨R,M,hr,hm,h⟩ := axis_bound (point_exponential standard_centred standard_unit)
  obtain ⟨d,hd,h'⟩ := field_scale hβ
  refine ⟨R*d,M,by positivity,hm,?_⟩
  filter_upwards [(ring_length hβ).eventually h,ring_close hβ,h'] with i hi h₁ h₃
  have hp := NeZero.pos (thermalRing (B i))
  exact ⟨h₃.1,fun n hn => (hi _ h₁ n hn).calibrate (squareAmplitude_pos hp) hd h₃.2 hr.le⟩

theorem field_axes (hβ : Tendsto B atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * B i)) atTop atTop) :
    ∃ R M : ℝ, 0 < R ∧ 0 < M ∧ ∀ᶠ i in atTop,
      0 < susceptibility (B i) standard ∧
      AxisBounded (L i) (B i) (fieldAmplitude (B i)) M R := by
  obtain ⟨R,M,hr,hm,h⟩ := field_axes_all hβ
  refine ⟨R,M,hr,hm,?_⟩
  filter_upwards [h,(ring_aspect hβ hl).eventually (eventually_ge_atTop 1)] with i hi h₂
  have hp := NeZero.pos (thermalRing (B i))
  have h₄ := (one_le_div (by positivity : (0:ℝ) < thermalRing (B i))).mp h₂
  exact ⟨hi.1,hi.2 _ (by exact_mod_cast h₄)⟩

theorem field_strength (hβ : 0 < β) (hb : 0 < fieldAmplitude β) :
    β * fieldCoupling β = (2*π/fieldLength β) * (fieldAmplitude β)⁻¹ := by
  rw [fieldCoupling]
  field_simp

theorem AxisBounded.weak [NeZero n]
    (h : AxisBounded n β (fieldAmplitude β) M R) (hr : 0 < R) (hm : 0 < M)
    (hβ : 0 < β) (hc : 0 < susceptibility β standard)
    (hf : ∑ a, f a = 0) (hv : FK.spinVariance f = 1)
    (hg : ∀ j, ∑ a, g j a = 0) (hg' : fieldSize g ≤ K * fieldLength β)
    (hs : 0 < s) (hs' : s*(6 + 2*π*K) ≤ R) (hk : 0 ≤ K)
    (hz : |z| < tiltRadius s M) (hne : z ≠ 0) (T : ℝ) :
    |weakReading β T f n g z / z -
      deriv (spatial β (β*T/(2*π)) f n g) 0 / susceptibility β standard| ≤
      (16*M/s/tiltRadius s M^2) * |z| := by
  have h₀ := fieldLength_pos hβ
  have h₁ : s*6 ≤ R := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hs.le).trans hs'
  have h₂ : s * (|2*π/fieldLength β| * fieldSize g) ≤ R := by
    rw [abs_of_pos (by positivity : 0 < 2*π/fieldLength β)]
    refine (mul_le_mul_of_nonneg_left ?_ hs.le).trans hs'
    refine (mul_le_mul_of_nonneg_left hg' (by positivity : 0 ≤ 2*π/fieldLength β)).trans ?_
    rw [← mul_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ h₀.ne']
    linarith
  obtain ⟨hb,hb'⟩ := fieldAmplitude_identity hβ hc
  have hh := h.field hm hr.le hg hs.le h₂
  rw [← field_strength hβ hb,← smul_smul,← map_smul,← map_smul] at hh
  have he := spatial_error hf hh (h.detector hm hr.le hf hv 0 hs.le h₁)
    hs hm (β*T/(2*π)) hz hne
  rw [hb',← div_eq_inv_mul _ (susceptibility β standard)] at he
  exact he

/-- Linearization with a volume, temperature and time independent error constant. -/
theorem weak_control (hβ : Tendsto B atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * B i)) atTop atTop) (hk : 0 ≤ K) :
    ∃ r J : ℝ, 0 < r ∧ 0 < J ∧ ∀ᶠ i in atTop,
      ∀ f : Colour → ℝ, ∑ a, f a = 0 → FK.spinVariance f = 1 →
      ∀ g : Fin (L i) → Colour → ℝ, (∀ j, ∑ a, g j a = 0) →
      fieldSize g ≤ K * fieldLength (B i) → ∀ T z : ℝ, |z| < r → z ≠ 0 →
      |weakReading (B i) T f (L i) g z / z -
        deriv (spatial (B i) (B i*T/(2*π)) f (L i) g) 0 / susceptibility (B i) standard| ≤
        J * |z| := by
  obtain ⟨R,M,hr,hm,h⟩ := field_axes hβ hl
  let s := R/(6 + 2*π*K)
  have hs : 0 < s := by unfold s; positivity
  have h₁ := tiltRadius_pos hs hm
  refine ⟨tiltRadius s M,16*M/s/tiltRadius s M^2,h₁,by positivity,?_⟩
  filter_upwards [hβ.eventually (eventually_gt_atTop 0),h,ring_nonzero hβ hl] with i hi h₂ hn
  let : NeZero (L i) := ⟨hn.ne'⟩
  intro f hf hv g hg hg' T z hz hne
  exact h₂.2.weak hr hm hi h₂.1 hf hv hg hg' hs (div_mul_cancel₀ _ (by positivity)).le hk hz hne T

end Quench.Potts.Three.Magnetic
end
