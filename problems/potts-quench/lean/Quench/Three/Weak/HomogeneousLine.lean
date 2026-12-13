module

public import Quench.Three.Weak.Homogeneous

/-!
# Uniform prepared fields on the infinite chain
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

/-- The infinite-chain release of a homogeneous preparation.
At each temperature the spatial limit is taken before varying the field. -/
def bulkReading (β T : ℝ) (f a : Colour → ℝ) (z : ℝ) :=
  (fieldAmplitude β)⁻¹ * Slab.signal β (β*T/(2*π)) f a (fieldCoupling β * z)

theorem bulk_limit (hβ : 0 < β) (T : ℝ) (f a : Colour → ℝ) (z : ℝ) :
    Tendsto (fun n => weakReading β T f n (fun _ => a) z) atTop
      (𝓝 (bulkReading β T f a z)) :=
  (Slab.signal_limit hβ _ _ _ _).const_mul _

/-- Exponential convergence to the infinite chain, uniformly at
low temperature even at nonzero scaled strength. -/
theorem bulk_truncate (hβ : Tendsto B atTop atTop) (hT : 0 ≤ T) :
    ∃ A r C : ℝ, 0 < A ∧ 0 < r ∧ 0 < C ∧ ∃ j : ℕ, 0 < j ∧ ∀ᶠ i in atTop,
      ∀ k : ℕ, j ≤ k → ∀ n : ℕ, A * k * (velocity ell*B i) ≤ n →
      ∀ f a : Colour → ℝ, ∑ c, f c = 0 → FK.spinVariance f = 1 →
        ∑ c, a c = 0 → FK.spinVariance a = 1 →
      ∀ u z : ℝ, |u| ≤ T → |z| ≤ r →
        |weakReading (B i) u f n (fun _ => a) z - bulkReading (B i) u f a z| ≤
          C * (1/2)^k := by
  obtain ⟨A,r,C,hA,hr,hC,j,hj,h⟩ := bulk_cut hβ hT
  refine ⟨A,r,C,hA,hr,hC,j,hj,?_⟩
  filter_upwards [h,hβ.eventually (eventually_gt_atTop 0)] with i hi hp
  intro k hk n hn f a hf hv ha hv' u z hu hz
  refine le_of_tendsto ((bulk_limit hp u f a z).const_sub _).abs ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (A*k*(velocity ell*B i)))] with m hm
  exact hi k hk n m hn hm f a hf hv ha hv' u z hu hz

theorem bulk_line_uniform (hβ : Tendsto B atTop atTop)
    (hu : Tendsto U atTop (𝓝 T)) (hz : Tendsto Z atTop (𝓝 0))
    (hne : ∀ᶠ i in atTop, Z i ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ f a : Colour → ℝ, ∑ c, f c = 0 → FK.spinVariance f = 1 →
      ∑ c, a c = 0 → FK.spinVariance a = 1 →
        |bulkReading (B i) (U i) f a (Z i) / Z i -
          spinDot f a * Thermal.profile x₀ (0,T)| ≤ ε := by
  obtain ⟨A,r,C,hA,hr,_,j,_,h⟩ := bulk_truncate hβ (by positivity : 0 ≤ |T|+1)
  obtain ⟨k,hk,hk₁,_⟩ := logarithmic_blocks hz hne
  let L := fun i => ⌈A * k i * (velocity ell*B i)⌉₊
  have hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * B i)) atTop atTop := by
    have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hk
    refine tendsto_atTop_mono' atTop ?_ (ht.const_mul_atTop hA)
    filter_upwards [hβ.eventually (eventually_gt_atTop 0)] with i hi
    exact (le_div_iff₀ (mul_pos speed_pos hi)).mpr (Nat.le_ceil _)
  have hc := hk₁.const_mul C
  rw [mul_zero] at hc
  have hz' := hz.abs
  rw [abs_zero] at hz'
  filter_upwards [h,bulk_weak_uniform hβ hl hu hz hne (half_pos hε),
    hk.eventually (eventually_ge_atTop j),hu.abs.eventually_lt_const (lt_add_one _),
    hz'.eventually_lt_const hr,hc.eventually_lt_const (half_pos hε)] with i hi he h₁ h₂ h₃ h₄
  intro f a hf hv ha hv'
  refine (abs_sub_le _ _ _).trans
    ((add_le_add ?_ (he f a hf hv ha hv')).trans_eq (add_halves ε))
  rw [abs_sub_comm,← sub_div,abs_div]
  have hh := hi _ h₁ (L i) (Nat.le_ceil _) f a hf hv ha hv' _ _ h₂.le h₃.le
  exact (div_le_div_of_nonneg_right hh (abs_nonneg _)).trans (by rw [mul_div_assoc]; exact h₄.le)

theorem bulk_line_weak (hβ : Tendsto B atTop atTop)
    (hu : Tendsto U atTop (𝓝 T)) (hz : Tendsto Z atTop (𝓝 0))
    (hne : ∀ᶠ i in atTop, Z i ≠ 0)
    {F G : ℕ → Colour → ℝ} (hf : ∀ i, ∑ c, F i c = 0) (hv : ∀ i, FK.spinVariance (F i) = 1)
    (hg : ∀ i, ∑ c, G i c = 0) (hw : ∀ i, FK.spinVariance (G i) = 1)
    (hp : Tendsto (fun i => spinDot (F i) (G i)) atTop (𝓝 b)) :
    Tendsto (fun i => bulkReading (B i) (U i) (F i) (G i) (Z i) / Z i)
      atTop (𝓝 (b * Thermal.profile x₀ (0,T))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [bulk_line_uniform hβ hu hz hne (half_pos hε),
    Metric.tendsto_nhds.mp (hp.mul_const (Thermal.profile x₀ (0,T))) _ (half_pos hε)]
    with i hi hi'
  rw [Real.dist_eq] at hi' ⊢
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_le_of_lt
    (hi _ _ (hf i) (hv i) (hg i) (hw i)) hi').trans_eq (add_halves _))

end Quench.Potts.Three.Magnetic
end
