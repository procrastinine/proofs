module

public import Quench.Three.Weak.BulkWindow

/-!
# The three-state homogeneous weak quench, without a bound on the total field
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

/-- Uniformity over spin directions, including orthogonal preparations,
in the unrestricted joint thermodynamic, thermal and weak-field limit. -/
theorem bulk_weak_uniform (hβ : Tendsto B atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * B i)) atTop atTop)
    (hu : Tendsto U atTop (𝓝 T)) (hz : Tendsto Z atTop (𝓝 0))
    (hne : ∀ᶠ i in atTop, Z i ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ f a : Colour → ℝ, ∑ c, f c = 0 → FK.spinVariance f = 1 →
      ∑ c, a c = 0 → FK.spinVariance a = 1 →
        |weakReading (B i) (U i) f (L i) (fun _ => a) (Z i) / Z i -
          spinDot f a * Thermal.profile x₀ (0,T)| ≤ ε := by
  obtain ⟨A,r,C,hA,hr,hC,j,_,h⟩ := bulk_cut hβ (by positivity : 0 ≤ |T|+1)
  obtain ⟨k,hk,hk₁,hk₂⟩ := logarithmic_blocks hz hne
  have hc := hk₁.const_mul C
  rw [mul_zero] at hc
  have hz' := hz.abs
  rw [abs_zero] at hz'
  have hw := bulk_window hβ hl hu hne hk hk₂ hA (half_pos hε)
  filter_upwards [h,hw,hk.eventually (eventually_ge_atTop j),
    hu.abs.eventually_lt_const (lt_add_one _),hz'.eventually_lt_const hr,
    hc.eventually_lt_const (half_pos hε)] with i hi hi' h₁ h₂ h₃ h₄
  intro f a hf hv ha hv'
  have hh : |weakReading (B i) (U i) f (L i) (fun _ => a) (Z i) -
      weakReading (B i) (U i) f (cutLength A (B i) (k i) (L i)) (fun _ => a) (Z i)| ≤
        C * (1/2)^k i := by
    rw [cutLength]
    by_cases he : L i ≤ ⌈A * k i * (velocity ell*B i)⌉₊
    · rw [min_eq_left he,sub_self,abs_zero]
      exact mul_nonneg (by positivity) (by positivity)
    rw [min_eq_right (le_of_not_ge he)]
    exact hi _ h₁ _ _ ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_of_not_ge he)))
      (Nat.le_ceil _) _ _ hf hv ha hv' _ _ h₂.le h₃.le
  refine (abs_sub_le _ _ _).trans
    ((add_le_add ?_ (hi' f a hf hv ha hv')).trans_eq (add_halves ε))
  rw [← sub_div,abs_div]
  exact (div_le_div_of_nonneg_right hh (abs_nonneg _)).trans (by rw [mul_div_assoc]; exact h₄.le)

/-- Uniform preparation at nonzero field followed by real-time release.
The susceptibility normalization and the age profile are independent
of the spin directions. The directions may vary with the system size. -/
theorem bulk_weak (hβ : Tendsto B atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * B i)) atTop atTop)
    (hu : Tendsto U atTop (𝓝 T)) (hz : Tendsto Z atTop (𝓝 0))
    (hne : ∀ᶠ i in atTop, Z i ≠ 0)
    {F G : ℕ → Colour → ℝ} (hf : ∀ i, ∑ c, F i c = 0) (hv : ∀ i, FK.spinVariance (F i) = 1)
    (hg : ∀ i, ∑ c, G i c = 0) (hw : ∀ i, FK.spinVariance (G i) = 1)
    (hp : Tendsto (fun i => spinDot (F i) (G i)) atTop (𝓝 b)) :
    Tendsto (fun i => weakReading (B i) (U i) (F i) (L i) (fun _ => G i) (Z i) / Z i)
      atTop (𝓝 (b * Thermal.profile x₀ (0,T))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [bulk_weak_uniform hβ hl hu hz hne (half_pos hε),
    Metric.tendsto_nhds.mp (hp.mul_const (Thermal.profile x₀ (0,T))) _ (half_pos hε)]
    with i hi hi'
  rw [Real.dist_eq] at hi' ⊢
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_le_of_lt
    (hi _ _ (hf i) (hv i) (hg i) (hw i)) hi').trans_eq (add_halves _))

/-- The measured spin and preparation spin agree. -/
theorem homogeneous (hβ : Tendsto B atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * B i)) atTop atTop)
    (hu : Tendsto U atTop (𝓝 T)) (hz : Tendsto Z atTop (𝓝 0))
    (hne : ∀ᶠ i in atTop, Z i ≠ 0)
    (hf : ∑ c, f c = 0) (hv : FK.spinVariance f = 1) :
    Tendsto (fun i => weakReading (B i) (U i) f (L i) (fun _ => f) (Z i) / Z i)
      atTop (𝓝 (Thermal.profile x₀ (0,T))) := by
  have h := bulk_weak hβ hl hu hz hne (F := fun _ => f) (G := fun _ => f)
    (fun _ => hf) (fun _ => hv) (fun _ => hf) (fun _ => hv)
    (tendsto_const_nhds (x := spinDot f f))
  rw [show spinDot f f = 1 by simpa [spinDot,FK.spinVariance,sq] using hv,one_mul] at h
  exact h

end Quench.Potts.Three.Magnetic
end
