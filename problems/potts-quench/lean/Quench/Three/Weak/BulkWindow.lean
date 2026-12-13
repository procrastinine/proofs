module

public import Quench.Three.Weak.BulkBlocks
public import Quench.Three.Weak.BulkSlope
public import Quench.Three.Weak.Bound

/-!
# Linearization on a slowly growing thermal window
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

local notation "x₀" => (2/15:ℝ)

theorem short_bulk (hβ : Tendsto B atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * B i)) atTop atTop)
    (hu : Tendsto U atTop (𝓝 T)) (hne : ∀ᶠ i in atTop, Z i ≠ 0)
    (hk : Tendsto k atTop atTop) (hz : Tendsto (fun i => (k i:ℝ)^2 * |Z i|) atTop (𝓝 0))
    {A : ℝ} (hA : 0 < A)
    (hsize : ∀ᶠ i in atTop, (L i:ℝ) ≤ k i * (A*(velocity ell*B i)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ f a : Colour → ℝ, ∑ c, f c = 0 → FK.spinVariance f = 1 →
      ∑ c, a c = 0 → FK.spinVariance a = 1 →
        |weakReading (B i) (U i) f (L i) (fun _ => a) (Z i) / Z i -
          spinDot f a * Thermal.profile x₀ (0,T)| ≤ ε := by
  obtain ⟨r,J,hr,hJ,h⟩ := scaled_control hβ hl (by positivity : 0 ≤ 6*A*(2*π))
  have hq := ((hz.const_mul J).add
    (((bulk_slope hβ hl hu).sub_const (Thermal.profile x₀ (0,T))).abs.const_mul 12))
  rw [sub_self,abs_zero,mul_zero,mul_zero,add_zero] at hq
  filter_upwards [h,hsize,hne,hk.eventually (eventually_ge_atTop 1),
    hz.eventually_lt_const hr,hq.eventually_lt_const hε,ring_nonzero hβ hl]
    with i hi h₀ he hk' hz' hq' hn
  intro f a hf hv ha hv'
  let : NeZero (L i) := ⟨hn.ne'⟩
  have hp : (1:ℝ) ≤ k i := by exact_mod_cast hk'
  have hb : fieldSize (fun _ : Fin (L i) => a) ≤
      k i * ((6*A*(2*π)) * fieldLength (B i)) := by
    refine (uniform_size hv' _).trans ((mul_le_mul_of_nonneg_right h₀
      (by norm_num : (0:ℝ) ≤ 6)).trans_eq ?_)
    unfold fieldLength
    field_simp
  have hz'' : (k i:ℝ) * |Z i| < r := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) hz'
    nlinarith
  have h₁ := hi f hf hv _ (fun _ => ha) (k i) (by linarith) hb (U i) (Z i) hz'' he
  rw [uniform_derivative _ _ hf hv,mul_div_assoc] at h₁
  have hs : |spinDot f a| ≤ 12 := (projection_size hv a).trans (by linarith [spin_size hv'])
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ ?_).trans hq'.le)
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)

theorem bulk_window (hβ : Tendsto B atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * B i)) atTop atTop)
    (hu : Tendsto U atTop (𝓝 T)) (hne : ∀ᶠ i in atTop, Z i ≠ 0)
    (hk : Tendsto k atTop atTop) (hz : Tendsto (fun i => (k i:ℝ)^2 * |Z i|) atTop (𝓝 0))
    {A : ℝ} (hA : 0 < A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ f a : Colour → ℝ, ∑ c, f c = 0 → FK.spinVariance f = 1 →
      ∑ c, a c = 0 → FK.spinVariance a = 1 →
        |weakReading (B i) (U i) f (cutLength A (B i) (k i) (L i)) (fun _ => a) (Z i) / Z i -
          spinDot f a * Thermal.profile x₀ (0,T)| ≤ ε :=
  short_bulk hβ (cut_long hβ hk hl hA) hu hne hk hz (by positivity : 0 < A+1)
    ((cut_short hβ hk hA).mono fun i hi => hi (L i)) hε

end Quench.Potts.Three.Magnetic
end
