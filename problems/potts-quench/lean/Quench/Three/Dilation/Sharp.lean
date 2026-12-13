module

public import Quench.Three.Dilation.Step

/-!
# A sharp point bound after taking the thermal limit

Iterate the block inequality at fixed exterior separation.
The inverse-square remainder decays by a factor one half at each
step. The surviving term has exactly twice the magnetic dimension
as its short-distance exponent.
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

theorem iterate {G : ℝ → ℝ} {A B : ℝ} (ha : 0 < A) (_hb : 0 < B)
    (h₁ : ∀ y ∈ Set.Ioc (0:ℝ) d, G y ≤ A*y^(-η₀) + 1/8 * G (y/2))
    (h₂ : ∀ y ∈ Set.Ioc (0:ℝ) d, G y ≤ B/y^2)
    (hy : y ∈ Set.Ioc (0:ℝ) d) : G y ≤ 2*A*y^(-η₀) := by
  have h (n : ℕ) : ∀ y ∈ Set.Ioc (0:ℝ) d,
      G y ≤ 2*A*y^(-η₀)+(1/2:ℝ)^n*(B/y^2) := by
    induction n with
    | zero =>
      intro y hy
      rw [pow_zero,one_mul]
      have := hy.1
      exact (h₂ y hy).trans (le_add_of_nonneg_left (by positivity))
    | succ n ih =>
      intro y hy
      have hp := hy.1
      have hm := ih _ ⟨half_pos hp,(half_le_self hp.le).trans hy.2⟩
      have hl : (2:ℝ)^η₀ ≤ 2 := by
        simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
          (by norm_num : η₀ ≤ 1)
      have hr : (y/2)^(-η₀) ≤ y^(-η₀)*2 := by
        rw [div_rpow hp.le (by norm_num),rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul]
        exact mul_le_mul_of_nonneg_left hl (by positivity)
      have hs : (1/2:ℝ)^(n+1)*(B/y^2) = 1/8*((1/2:ℝ)^n*(B/(y/2)^2)) := by
        rw [pow_succ]
        ring
      rw [hs]
      have ht := mul_le_mul_of_nonneg_left hr (by positivity : (0:ℝ) ≤ 2*A)
      have hh : 0 ≤ A*y^(-η₀) := by positivity
      linarith only [h₁ y hy,hm,ht,hh]
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (B/y^2)).const_add (2*A*y^(-η₀))
  rw [zero_mul,add_zero] at ht
  exact ge_of_tendsto ht (.of_forall fun n => h n y hy)

theorem rate_floor (a : Label) : -(2*π/15) ≤ a.rate := by
  have h := energy_nonneg a
  rw [energy] at h
  linarith only [(le_div_iff₀ (by positivity : 0 < 2*π)).mp h]

theorem Realization.nonneg [∀ i, NeZero (N i)] {S : ∀ i, RowSpectrum Colour (N i)}
    {w : Weights} (h : Realization v S f w) (p : Label × Label) : 0 ≤ w p :=
  h.weights.nonneg (.of_forall h.positive) p

theorem Realization.heat_mono [∀ i, NeZero (N i)] {S : ∀ i, RowSpectrum Colour (N i)}
    {w : Weights} (h : Realization v S f w) (hx : 0 < x) (hy : 0 < y) (hz : x ≤ z) :
    heat w z y ≤ exp (2*π/15*z) * heat w x y := by
  rw [heat,heat,← tsum_mul_left]
  refine (h.summable (hx.trans_le hz) hy).tsum_le_tsum ?_
    ((h.summable hx hy).mul_left _)
  intro p
  unfold density
  rw [mul_left_comm (exp _),← mul_assoc (exp _),← exp_add (2*π/15*z)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr ?_) (exp_pos _).le) (h.nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_left (rate_floor p.1) (sub_nonneg.mpr hz),
    mul_pos Real.pi_pos hx]

theorem sharp (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) (hz : 0 < z) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} {v : Ultrafilter ι} {N : ι → ℕ} [∀ i, NeZero (N i)]
      {S : ∀ i, RowSpectrum Colour (N i)} {w y}, Realization v S f w →
      y ∈ Set.Ioc (0:ℝ) (min 1 (z/2)) → heat w z y ≤ C*y^(-η₀) := by
  let d := min 1 (z/2)
  have hd : d ∈ Set.Ioc (0:ℝ) 1 := ⟨lt_min one_pos (half_pos hz),min_le_left _ _⟩
  obtain ⟨A,hA,h⟩ := step hf hv hd
  obtain ⟨B,hB,h'⟩ := rough hf hv hd
  refine ⟨exp (2*π/15*z)*(2*A),by positivity,?_⟩
  intro ι v N hn S w y hw hy
  have he : d+y ≤ z := by
    have h₀ : d ≤ z/2 := min_le_right _ _
    exact (add_le_add h₀ (hy.2.trans h₀)).trans_eq (add_halves z)
  rw [mul_assoc]
  exact (hw.heat_mono (add_pos hd.1 hy.1) hy.1 he).trans
    (mul_le_mul_of_nonneg_left (iterate (G := fun a => heat w (d+a) a) hA hB
      (fun _ hh => h hw hh) (fun _ hh => h' hw hh) hy) (exp_pos _).le)

end Quench.Potts.Three.Magnetic.Dilation
