module

public import Quench.Potts.Marks.ArcQuadrature
public import Quench.Three.WindowTraces
public import Quench.Potts.Marks.Incoming

/-!
# Quantum and square thermal harmonics on long three-state rings

The spatial period may grow like the thermal length times its
logarithm. The estimate is uniform over all positions and all
real one-colour marks of variance one. There is no parity restriction
on either of the two periods.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three

open Filter Topology Real RowSpectrum SpinTorus Arc Spectral

variable {a b δ : ℝ} {f : Colour → ℝ}

theorem harmonic_cost (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < δ) :
    ∀ᶠ M : ℕ in atTop,
      (a*(M:ℝ)^(δ/3)*(1+log M) + b) / M ≤ (M:ℝ)^(δ-1) := by
  have hp : 0 < δ/3 := by positivity
  let C := a * (1+1/(δ/3)) + b
  have hdiv := (tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0,hdiv.eventually (eventually_ge_atTop C),
    hdiv.eventually (eventually_ge_atTop 1)] with M hM hc h₁
  let r := (M:ℝ)^(δ/3)
  change C ≤ r at hc
  change 1 ≤ r at h₁
  have hl : 1+log M ≤ r*(1+1/(δ/3)) := by
    rw [mul_add,mul_one,mul_one_div]
    exact add_le_add h₁ (Real.log_le_rpow_div (Nat.cast_nonneg _) hp)
  rw [Real.rpow_sub (by positivity),Real.rpow_one]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hr := zero_lt_one.trans_le h₁
  calc
    _ ≤ a*r * (r*(1+1/(δ/3))) + b*r^2 :=
      add_le_add (mul_le_mul_of_nonneg_left hl (by positivity))
        (le_mul_of_one_le_right hb (one_le_pow₀ h₁))
    _ = C * r^2 := by unfold C;ring
    _ ≤ r * r^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = (M:ℝ)^δ := by
      unfold r
      rw [sq,← Real.rpow_add (by positivity),← Real.rpow_add (by positivity)]
      congr 1
      ring

theorem timeMode_rate (K : ℝ) (k : ℤ) (hd : 0 < δ) :
    ∀ᶠ M : ℕ in atTop, ∀ [NeZero M] (L : ℕ) [NeZero L],
      M ≤ L → (L:ℝ) ≤ K*M*log M → ∀ β : ℝ, 0 ≤ β → |velocity ell*β-M| ≤ 1 →
      ∀ (e : ℝ) (f : Colour → ℝ), FK.spinVariance f = 1 → ∀ j : Fin L,
        ‖Spatial.timeMode e β f k j.val L - SpinTorus.timeMode normalization f k M j‖ ≤
          (M:ℝ)^(δ-1) := by
  obtain ⟨θ₀,hθ₀,hθ⟩ := window_traces K (show 0 < δ/3 by positivity)
  obtain ⟨θ,ht,ht'⟩ := exists_between hθ₀.2
  obtain ⟨d,hd',he⟩ := retained_exists (hθ₀.1.trans ht) ht'
  have hq : 0 < q Colour := Nat.cast_pos.mpr Fintype.card_pos
  have hp := cost_pos d
  have hc := harmonic_cost (a := 8*q Colour*cost d) (b := 8*π*|(k:ℝ)| * q Colour)
    (by positivity) (by positivity) hd
  filter_upwards [he,hθ θ ⟨ht,ht'⟩,hc] with M hm h₁ h₂
  intro _ L _ hl hu β hβ ht e f hf j
  obtain ⟨S,hS,_⟩ := exists_orthonormal Colour L (Equiv.refl Colour)
  have hZ := h₁ L hl hu (velocity ell*β) ht S
  change S.squareSize ell ⌊θ*M⌋₊ + _ ≤ _ at hZ
  rw [← S.both_sum] at hZ
  exact (hS.harmonic_error calibrated hq.le (unit_spin_bound hf) e j k hd'
    hl hβ ht hm (by positivity) hZ).trans h₂

theorem timeMode_bound (K : ℝ) (k : ℤ) :
    ∀ᶠ M : ℕ in atTop, ∀ [NeZero M] (L : ℕ) [NeZero L],
      M ≤ L → (L:ℝ) ≤ K*M*log M → ∀ β : ℝ, 0 ≤ β → |velocity ell*β-M| ≤ 1 →
      ∀ (e : ℝ) (f : Colour → ℝ), FK.spinVariance f = 1 → ∀ j : Fin L,
        ‖Spatial.timeMode e β f k j.val L - SpinTorus.timeMode normalization f k M j‖ ≤
          (M:ℝ)^(-(119/120:ℝ)) := by
  simpa only [show (1:ℝ)/120-1= -(119/120:ℝ) by norm_num]
    using timeMode_rate K k (show (0:ℝ) < 1/120 by norm_num)

end Quench.Potts.Three
