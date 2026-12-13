module

public import Quench.Three.Weak.Bound

/-!
# The simultaneous weak field and low temperature limit on the microscopic ring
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

theorem weak_derivative_uniform (hβ : Tendsto B atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * B i)) atTop atTop)
    (hu : Tendsto U atTop (𝓝 T)) (hk : 0 ≤ K) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ f : Colour → ℝ, ∑ a, f a = 0 → FK.spinVariance f = 1 →
      ∀ g : Fin (L i) → Colour → ℝ, fieldSize g ≤ K * fieldLength (B i) →
      |deriv (spatial (B i) (B i*U i/(2*π)) f (L i) g) 0 / susceptibility (B i) standard -
        weakTarget (B i) T f g| ≤ ε := by
  have hp := point_pos (by norm_num : 0 < x₀) (by norm_num) (0,0)
  let δ := ε/(1+4*K+2*K*pointProfile x₀ (0,0))
  have hd : 0 < δ := by unfold δ; positivity
  have hh := normalized_limit (scale_pos standard_centred standard_unit hβ)
    (finite_static standard_centred standard_unit hβ hl)
    (susceptibility_limit standard_centred standard_unit hβ)
  filter_upwards [hβ.eventually (eventually_gt_atTop 0),ring_nonzero hβ hl,
    hh.eventually (lt_mem_nhds zero_lt_one),hh.eventually (gt_mem_nhds (one_lt_two)),
    Metric.tendsto_nhds.mp hh δ hd,spatial_uniform hβ hl hu hd] with i hi hn hc h₂ h₃ h₄
  let : NeZero (L i) := ⟨hn.ne'⟩
  intro f hf hv g hg
  have he := h₄ f hf hv g
  rw [unit_mode hf hv standard_centred standard_unit,mul_div_assoc] at he
  rw [Real.dist_eq] at h₃
  have h₁ := weakTarget_error hv hi hg hd he
  refine (weak_combine (div_ne_zero_iff.mp hc.ne' |>.1) ?_ h₁
    (weakTarget_size hv hi hg T) ((abs_of_pos hc).le.trans h₂.le) h₃.le).trans_eq ?_
  · rw [sub_self,abs_zero]
    exact hd.le
  exact div_mul_cancel₀ _ (by positivity)

/-- After fixing any total strength bound, the estimate holds simultaneously
for every preparation, every centred unit detector and every sufficiently small
nonzero field. The time can vary with the temperature. -/
theorem weak_uniform (hβ : Tendsto B atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * B i)) atTop atTop)
    (hu : Tendsto U atTop (𝓝 T)) (hk : 0 ≤ K) :
    ∃ r J : ℝ, 0 < r ∧ 0 < J ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in atTop, ∀ f : Colour → ℝ, ∑ a, f a = 0 → FK.spinVariance f = 1 →
      ∀ g : Fin (L i) → Colour → ℝ, (∀ j, ∑ a, g j a = 0) →
      fieldSize g ≤ K * fieldLength (B i) → ∀ z : ℝ, |z| < r → z ≠ 0 →
      |weakReading (B i) (U i) f (L i) g z / z - weakTarget (B i) T f g| ≤ J * |z| + ε := by
  obtain ⟨r,J,hr,hJ,h⟩ := weak_control hβ hl hk
  refine ⟨r,J,hr,hJ,fun ε hε => ?_⟩
  filter_upwards [h,weak_derivative_uniform hβ hl hu hk hε] with i hi h₁
  intro f hf hv g hg h₂ z hz hne
  exact (abs_sub_le _ _ _).trans (add_le_add (hi _ hf hv _ hg h₂ _ z hz hne)
    (h₁ _ hf hv _ h₂))

/-- A weak preparation converges whenever the projection of its rescaled source
against the universal kernel has a limit. -/
theorem weak_limit (hβ : Tendsto B atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * B i)) atTop atTop)
    (hu : Tendsto U atTop (𝓝 T)) (hz : Tendsto Z atTop (𝓝 0))
    (hne : ∀ᶠ i in atTop, Z i ≠ 0)
    {F : ℕ → Colour → ℝ} {G : ∀ i, Fin (L i) → Colour → ℝ}
    (hf : ∀ i, ∑ a, F i a = 0) (hv : ∀ i, FK.spinVariance (F i) = 1)
    (hg : ∀ i j, ∑ a, G i j a = 0) (hk : 0 ≤ K)
    (hk' : ∀ᶠ i in atTop, fieldSize (G i) ≤ K * fieldLength (B i))
    (h : Tendsto (fun i => weakTarget (B i) T (F i) (G i)) atTop (𝓝 b)) :
    Tendsto (fun i => weakReading (B i) (U i) (F i) (L i) (G i) (Z i) / Z i)
      atTop (𝓝 b) := by
  obtain ⟨r,J,hr,hJ,hh⟩ := weak_uniform hβ hl hu hk
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε/4 := by positivity
  have ha := hz.abs
  rw [abs_zero] at ha
  filter_upwards [hne,hh _ he,hk',ha.eventually (gt_mem_nhds hr),
    ha.eventually (gt_mem_nhds (div_pos he hJ)),Metric.tendsto_nhds.mp h _ he]
    with i hi h₁ h₂ h₃ h₄ h₅
  rw [Real.dist_eq] at h₅ ⊢
  have h₆ := (lt_div_iff₀ hJ).mp h₄
  refine (abs_sub_le _ (weakTarget (B i) T (F i) (G i)) _).trans_lt ?_
  exact (add_le_add (h₁ _ (hf i) (hv i) _ (hg i) h₂ _ h₃ hi) h₅.le).trans_lt (by linarith)

end Quench.Potts.Three.Magnetic
end
